/-!
# A term model for  x = ((((y*y)*z)*w)*z)*(x*(z*(z*z)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A74726e9163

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

/-- rule 1:  (node (node (node (node X0 X0) X1) X2) X1) * (node X3 (node X1 (node X1 X1)))  ->  X3 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (r (l a))) (r (l (l a)))) ∧ b = (node (l b) (node (r (l (l a))) (node (r (l (l a))) (r (l (l a))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 X0) X1) X2) X1) ∧ b = (node X3 (node X1 (node X1 X1))) :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (l a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node (node X0 X0) X1) X2) X1) (node X3 (node X1 (node X1 X1))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op (op v1 v1) v2) v3) v2) (op v0 (op v2 (op v2 v2)))) := by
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
  show v0 = (op (op (op (op (node v1 v1) v2) v3) v2) (op v0 (op v2 (op v2 v2))))
  have hn4 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  by_cases hm5 : c2 (node v1 v1) v2
  · obtain ⟨p1014, p1015, p1016, ea5, eb5⟩ := c2_elim hm5
    have e5_0 : (node p1016 (node v1 (node v1 v1))) = v2 := by grind
    subst e5_0
    have e5_1 : v1 = p1014 := by grind
    subst e5_1
    have e5_2 : v1 = p1015 := by grind
    subst e5_2
    rw [op_c2 hn4 hm5]
    show v0 = (op (op (op p1016 v3) (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
    by_cases hm6 : c1 p1016 v3
    · obtain ⟨p1020, p1021, p1022, p1023, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node p1023 (node p1021 (node p1021 p1021))) = v3 := by grind
      subst e6_0
      have e6_1 : (node (node (node (node p1020 p1020) p1021) p1022) p1021) = p1016 := by grind
      subst e6_1
      rw [op_c1 hm6]
      show v0 = (op (op p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
      by_cases hm7 : c1 p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))
      · obtain ⟨p1028, p1029, p1030, p1031, ea7, eb7⟩ := c1_elim hm7
        have e7_0 : (node (node (node (node p1028 p1028) v1) p1030) v1) = p1023 := by grind
        subst e7_0
        have e7_1 : v1 = p1029 := by grind
        subst e7_1
        have e7_2 : (node (node (node (node p1020 p1020) p1021) p1022) p1021) = p1031 := by grind
        subst e7_2
        rw [op_c1 hm7]
        show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
        have hn8 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
          intro h
          obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn9 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
          intro h
          obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn10 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
          intro h
          obtain ⟨p1043, p1044, p1045, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn8 hn9 hn10]
        show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
        have hn11 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
          intro h
          obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn12 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
          intro h
          obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn13 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
          intro h
          obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn11 hn12 hn13]
        show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
        have hn14 : ¬ c1 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
          intro h
          obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn15 : ¬ c2 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
          intro h
          obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn16 : ¬ c3 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
          intro h
          obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn14 hn15 hn16]
        show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
        have hn17 : ¬ c1 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := by
          intro h
          obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn18 : ¬ c2 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy19 : c3 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := c3_intro (node (node (node (node p1020 p1020) p1021) p1022) p1021) v0 v1
        rw [op_c3 hn17 hn18 hy19]
        show v0 = v0
        rfl
      · by_cases hm20 : c2 p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))
        · obtain ⟨p1076, p1077, p1078, ea20, eb20⟩ := c2_elim hm20
          have e20_0 : (node p1076 v1) = p1023 := by grind
          subst e20_0
          have e20_1 : v1 = p1077 := by grind
          subst e20_1
          have e20_2 : (node (node (node (node p1020 p1020) p1021) p1022) p1021) = p1078 := by grind
          subst e20_2
          rw [op_c2 hm7 hm20]
          show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
          have hn21 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn22 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn23 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn21 hn22 hn23]
          show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
          have hn24 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1096, p1097, p1098, p1099, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn25 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1100, p1101, p1102, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn26 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1103, p1104, p1105, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn24 hn25 hn26]
          show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
          have hn27 : ¬ c1 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn28 : ¬ c2 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn29 : ¬ c3 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn27 hn28 hn29]
          show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
          have hn30 : ¬ c1 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := by
            intro h
            obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn31 : ¬ c2 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := by
            intro h
            obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy32 : c3 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := c3_intro (node (node (node (node p1020 p1020) p1021) p1022) p1021) v0 v1
          rw [op_c3 hn30 hn31 hy32]
          show v0 = v0
          rfl
        · by_cases hm33 : c3 p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))
          · obtain ⟨p1126, p1127, p1128, ea33, eb33⟩ := c3_elim hm33
            have e33_0 : (node p1023 (node p1128 (node p1128 p1128))) = v1 := by grind
            subst e33_0
            have e33_1 : p1023 = p1126 := by grind
            subst e33_1
            have e33_2 : (node (node (node (node p1020 p1020) p1021) p1022) p1021) = p1127 := by grind
            subst e33_2
            rw [op_c3 hm7 hm20 hm33]
            show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))))
            have hn34 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) := by
              intro h
              obtain ⟨p1139, p1140, p1141, p1142, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn35 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) := by
              intro h
              obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn36 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) := by
              intro h
              obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn34 hn35 hn36]
            show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))))
            have hn37 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))) := by
              intro h
              obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn38 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))) := by
              intro h
              obtain ⟨p1153, p1154, p1155, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn39 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))) := by
              intro h
              obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn37 hn38 hn39]
            show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (op v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))))
            have hn40 : ¬ c1 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))))) := by
              intro h
              obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn41 : ¬ c2 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))))) := by
              intro h
              obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn42 : ¬ c3 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))))) := by
              intro h
              obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn40 hn41 hn42]
            show v0 = (op (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))))
            have hn43 : ¬ c1 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))) := by
              intro h
              obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn44 : ¬ c2 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))) := by
              intro h
              obtain ⟨p1173, p1174, p1175, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy45 : c3 (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128)))))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node (node p1023 (node p1128 (node p1128 p1128))) (node (node p1023 (node p1128 (node p1128 p1128))) (node p1023 (node p1128 (node p1128 p1128))))))))) := c3_intro (node (node (node (node p1020 p1020) p1021) p1022) p1021) v0 (node p1023 (node p1128 (node p1128 p1128)))
            rw [op_c3 hn43 hn44 hy45]
            show v0 = v0
            rfl
          · rw [op_free hm7 hm20 hm33]
            show v0 = (op (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
            have hn46 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1179, p1180, p1181, p1182, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn47 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1183, p1184, p1185, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn48 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1186, p1187, p1188, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn46 hn47 hn48]
            show v0 = (op (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (op v0 (op (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
            have hn49 : ¬ c1 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1189, p1190, p1191, p1192, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn50 : ¬ c2 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn51 : ¬ c3 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn49 hn50 hn51]
            show v0 = (op (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (op v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
            have hn52 : ¬ c1 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn53 : ¬ c2 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn54 : ¬ c3 v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn52 hn53 hn54]
            show v0 = (op (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))))
            by_cases hm55 : c1 (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))))))
            · obtain ⟨p1209, p1210, p1211, p1212, ea55, eb55⟩ := c1_elim hm55
              have e55_0 : (node (node (node p1209 p1209) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) p1211) = p1023 := by grind
              subst e55_0
              have e55_1 : (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) = p1210 := by grind
              subst e55_1
              have e55_2 : v0 = p1212 := by grind
              subst e55_2
              rw [op_c1 hm55]
              show v0 = v0
              rfl
            · have hy56 : c2 (node p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))) (node v0 (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1)))))) := c2_intro p1023 (node (node (node (node (node p1020 p1020) p1021) p1022) p1021) (node v1 (node v1 v1))) v0
              rw [op_c2 hm55 hy56]
              show v0 = v0
              rfl
    · by_cases hm57 : c2 p1016 v3
      · obtain ⟨p1230, p1231, p1232, ea57, eb57⟩ := c2_elim hm57
        have e57_0 : (node p1232 (node p1231 (node p1231 p1231))) = v3 := by grind
        subst e57_0
        have e57_1 : (node p1230 p1231) = p1016 := by grind
        subst e57_1
        rw [op_c2 hm6 hm57]
        show v0 = (op (op p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
        by_cases hm58 : c1 p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))
        · obtain ⟨p1240, p1241, p1242, p1243, ea58, eb58⟩ := c1_elim hm58
          have e58_0 : (node (node (node (node p1240 p1240) v1) p1242) v1) = p1232 := by grind
          subst e58_0
          have e58_1 : v1 = p1241 := by grind
          subst e58_1
          have e58_2 : (node p1230 p1231) = p1243 := by grind
          subst e58_2
          rw [op_c1 hm58]
          show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
          have hn59 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1252, p1253, p1254, p1255, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn60 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1256, p1257, p1258, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn61 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
            intro h
            obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn59 hn60 hn61]
          show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
          have hn62 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn63 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1266, p1267, p1268, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn64 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
            intro h
            obtain ⟨p1269, p1270, p1271, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn62 hn63 hn64]
          show v0 = (op (node p1230 p1231) (op v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
          have hn65 : ¬ c1 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1272, p1273, p1274, p1275, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn66 : ¬ c2 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1276, p1277, p1278, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn67 : ¬ c3 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
            intro h
            obtain ⟨p1279, p1280, p1281, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn65 hn66 hn67]
          show v0 = (op (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
          have hn68 : ¬ c1 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := by
            intro h
            obtain ⟨p1282, p1283, p1284, p1285, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn69 : ¬ c2 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := by
            intro h
            obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy70 : c3 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := c3_intro (node p1230 p1231) v0 v1
          rw [op_c3 hn68 hn69 hy70]
          show v0 = v0
          rfl
        · by_cases hm71 : c2 p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))
          · obtain ⟨p1292, p1293, p1294, ea71, eb71⟩ := c2_elim hm71
            have e71_0 : (node p1292 v1) = p1232 := by grind
            subst e71_0
            have e71_1 : v1 = p1293 := by grind
            subst e71_1
            have e71_2 : (node p1230 p1231) = p1294 := by grind
            subst e71_2
            rw [op_c2 hm58 hm71]
            show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
            have hn72 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1306, p1307, p1308, p1309, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn73 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1310, p1311, p1312, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn74 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1313, p1314, p1315, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn72 hn73 hn74]
            show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
            have hn75 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn76 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn77 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn75 hn76 hn77]
            show v0 = (op (node p1230 p1231) (op v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
            have hn78 : ¬ c1 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1326, p1327, p1328, p1329, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn79 : ¬ c2 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1330, p1331, p1332, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn80 : ¬ c3 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1333, p1334, p1335, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn78 hn79 hn80]
            show v0 = (op (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
            have hn81 : ¬ c1 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := by
              intro h
              obtain ⟨p1336, p1337, p1338, p1339, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn82 : ¬ c2 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := by
              intro h
              obtain ⟨p1340, p1341, p1342, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy83 : c3 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := c3_intro (node p1230 p1231) v0 v1
            rw [op_c3 hn81 hn82 hy83]
            show v0 = v0
            rfl
          · by_cases hm84 : c3 p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))
            · obtain ⟨p1346, p1347, p1348, ea84, eb84⟩ := c3_elim hm84
              have e84_0 : (node p1232 (node p1348 (node p1348 p1348))) = v1 := by grind
              subst e84_0
              have e84_1 : p1232 = p1346 := by grind
              subst e84_1
              have e84_2 : (node p1230 p1231) = p1347 := by grind
              subst e84_2
              rw [op_c3 hm58 hm71 hm84]
              show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (op (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))))
              have hn85 : ¬ c1 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) := by
                intro h
                obtain ⟨p1363, p1364, p1365, p1366, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn86 : ¬ c2 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) := by
                intro h
                obtain ⟨p1367, p1368, p1369, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn87 : ¬ c3 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) := by
                intro h
                obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn85 hn86 hn87]
              show v0 = (op (node p1230 p1231) (op v0 (op (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))))
              have hn88 : ¬ c1 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))) := by
                intro h
                obtain ⟨p1373, p1374, p1375, p1376, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn89 : ¬ c2 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))) := by
                intro h
                obtain ⟨p1377, p1378, p1379, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn90 : ¬ c3 (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))) := by
                intro h
                obtain ⟨p1380, p1381, p1382, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn88 hn89 hn90]
              show v0 = (op (node p1230 p1231) (op v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))))
              have hn91 : ¬ c1 v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))))) := by
                intro h
                obtain ⟨p1383, p1384, p1385, p1386, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn92 : ¬ c2 v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))))) := by
                intro h
                obtain ⟨p1387, p1388, p1389, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn93 : ¬ c3 v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))))) := by
                intro h
                obtain ⟨p1390, p1391, p1392, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn91 hn92 hn93]
              show v0 = (op (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))))
              have hn94 : ¬ c1 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))) := by
                intro h
                obtain ⟨p1393, p1394, p1395, p1396, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn95 : ¬ c2 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))) := by
                intro h
                obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy96 : c3 (node p1230 p1231) (node v0 (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348)))))) (node (node p1230 p1231) (node (node p1232 (node p1348 (node p1348 p1348))) (node (node p1232 (node p1348 (node p1348 p1348))) (node p1232 (node p1348 (node p1348 p1348))))))))) := c3_intro (node p1230 p1231) v0 (node p1232 (node p1348 (node p1348 p1348)))
              rw [op_c3 hn94 hn95 hy96]
              show v0 = v0
              rfl
            · rw [op_free hm58 hm71 hm84]
              show v0 = (op (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
              have hn97 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1403, p1404, p1405, p1406, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn98 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1407, p1408, p1409, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn99 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn97 hn98 hn99]
              show v0 = (op (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (op v0 (op (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
              have hn100 : ¬ c1 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn101 : ¬ c2 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1417, p1418, p1419, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn102 : ¬ c3 (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn100 hn101 hn102]
              show v0 = (op (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (op v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
              have hn103 : ¬ c1 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1423, p1424, p1425, p1426, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn104 : ¬ c2 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn105 : ¬ c3 v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1430, p1431, p1432, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn103 hn104 hn105]
              show v0 = (op (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))))
              by_cases hm106 : c1 (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1))))))
              · obtain ⟨p1433, p1434, p1435, p1436, ea106, eb106⟩ := c1_elim hm106
                have e106_0 : (node (node (node p1433 p1433) (node (node p1230 p1231) (node v1 (node v1 v1)))) p1435) = p1232 := by grind
                subst e106_0
                have e106_1 : (node (node p1230 p1231) (node v1 (node v1 v1))) = p1434 := by grind
                subst e106_1
                have e106_2 : v0 = p1436 := by grind
                subst e106_2
                rw [op_c1 hm106]
                show v0 = v0
                rfl
              · have hy107 : c2 (node p1232 (node (node p1230 p1231) (node v1 (node v1 v1)))) (node v0 (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node (node p1230 p1231) (node v1 (node v1 v1))) (node (node p1230 p1231) (node v1 (node v1 v1)))))) := c2_intro p1232 (node (node p1230 p1231) (node v1 (node v1 v1))) v0
                rw [op_c2 hm106 hy107]
                show v0 = v0
                rfl
      · by_cases hm108 : c3 p1016 v3
        · obtain ⟨p1458, p1459, p1460, ea108, eb108⟩ := c3_elim hm108
          have e108_0 : (node p1459 (node (node p1016 (node p1460 (node p1460 p1460))) (node (node p1016 (node p1460 (node p1460 p1460))) (node p1016 (node p1460 (node p1460 p1460)))))) = v3 := by grind
          subst e108_0
          have e108_1 : p1016 = p1458 := by grind
          subst e108_1
          rw [op_c3 hm6 hm57 hm108]
          show v0 = (op (op p1459 (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
          by_cases hm109 : c1 p1459 (node p1016 (node v1 (node v1 v1)))
          · obtain ⟨p1471, p1472, p1473, p1474, ea109, eb109⟩ := c1_elim hm109
            have e109_0 : (node (node (node (node p1471 p1471) v1) p1473) v1) = p1459 := by grind
            subst e109_0
            have e109_1 : v1 = p1472 := by grind
            subst e109_1
            have e109_2 : p1016 = p1474 := by grind
            subst e109_2
            rw [op_c1 hm109]
            show v0 = (op p1016 (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
            have hn110 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1486, p1487, p1488, p1489, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn111 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1490, p1491, p1492, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn112 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
              intro h
              obtain ⟨p1493, p1494, p1495, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn110 hn111 hn112]
            show v0 = (op p1016 (op v0 (op (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
            have hn113 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn114 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1500, p1501, p1502, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn115 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
              intro h
              obtain ⟨p1503, p1504, p1505, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn113 hn114 hn115]
            show v0 = (op p1016 (op v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
            have hn116 : ¬ c1 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1506, p1507, p1508, p1509, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn117 : ¬ c2 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn118 : ¬ c3 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
              intro h
              obtain ⟨p1513, p1514, p1515, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn116 hn117 hn118]
            show v0 = (op p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
            have hn119 : ¬ c1 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := by
              intro h
              obtain ⟨p1516, p1517, p1518, p1519, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn120 : ¬ c2 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := by
              intro h
              obtain ⟨p1520, p1521, p1522, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy121 : c3 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := c3_intro p1016 v0 v1
            rw [op_c3 hn119 hn120 hy121]
            show v0 = v0
            rfl
          · by_cases hm122 : c2 p1459 (node p1016 (node v1 (node v1 v1)))
            · obtain ⟨p1526, p1527, p1528, ea122, eb122⟩ := c2_elim hm122
              have e122_0 : (node p1526 v1) = p1459 := by grind
              subst e122_0
              have e122_1 : v1 = p1527 := by grind
              subst e122_1
              have e122_2 : p1016 = p1528 := by grind
              subst e122_2
              rw [op_c2 hm109 hm122]
              show v0 = (op p1016 (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
              have hn123 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1543, p1544, p1545, p1546, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn124 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1547, p1548, p1549, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn125 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                intro h
                obtain ⟨p1550, p1551, p1552, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn123 hn124 hn125]
              show v0 = (op p1016 (op v0 (op (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
              have hn126 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1553, p1554, p1555, p1556, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn127 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1557, p1558, p1559, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn128 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                intro h
                obtain ⟨p1560, p1561, p1562, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn126 hn127 hn128]
              show v0 = (op p1016 (op v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
              have hn129 : ¬ c1 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1563, p1564, p1565, p1566, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn130 : ¬ c2 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1567, p1568, p1569, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn131 : ¬ c3 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                intro h
                obtain ⟨p1570, p1571, p1572, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn129 hn130 hn131]
              show v0 = (op p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
              have hn132 : ¬ c1 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := by
                intro h
                obtain ⟨p1573, p1574, p1575, p1576, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn133 : ¬ c2 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := by
                intro h
                obtain ⟨p1577, p1578, p1579, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy134 : c3 p1016 (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := c3_intro p1016 v0 v1
              rw [op_c3 hn132 hn133 hy134]
              show v0 = v0
              rfl
            · by_cases hm135 : c3 p1459 (node p1016 (node v1 (node v1 v1)))
              · obtain ⟨p1583, p1584, p1585, ea135, eb135⟩ := c3_elim hm135
                have e135_0 : (node p1459 (node p1585 (node p1585 p1585))) = v1 := by grind
                subst e135_0
                have e135_1 : p1459 = p1583 := by grind
                subst e135_1
                have e135_2 : p1016 = p1584 := by grind
                subst e135_2
                rw [op_c3 hm109 hm122 hm135]
                show v0 = (op p1016 (op v0 (op (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (op (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))))
                have hn136 : ¬ c1 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) := by
                  intro h
                  obtain ⟨p1603, p1604, p1605, p1606, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn137 : ¬ c2 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) := by
                  intro h
                  obtain ⟨p1607, p1608, p1609, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn138 : ¬ c3 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) := by
                  intro h
                  obtain ⟨p1610, p1611, p1612, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn136 hn137 hn138]
                show v0 = (op p1016 (op v0 (op (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))))
                have hn139 : ¬ c1 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))) := by
                  intro h
                  obtain ⟨p1613, p1614, p1615, p1616, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn140 : ¬ c2 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))) := by
                  intro h
                  obtain ⟨p1617, p1618, p1619, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn141 : ¬ c3 (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))) := by
                  intro h
                  obtain ⟨p1620, p1621, p1622, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn139 hn140 hn141]
                show v0 = (op p1016 (op v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))))
                have hn142 : ¬ c1 v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))))) := by
                  intro h
                  obtain ⟨p1623, p1624, p1625, p1626, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn143 : ¬ c2 v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))))) := by
                  intro h
                  obtain ⟨p1627, p1628, p1629, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn144 : ¬ c3 v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))))) := by
                  intro h
                  obtain ⟨p1630, p1631, p1632, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn142 hn143 hn144]
                show v0 = (op p1016 (node v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))))
                have hn145 : ¬ c1 p1016 (node v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))) := by
                  intro h
                  obtain ⟨p1633, p1634, p1635, p1636, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn146 : ¬ c2 p1016 (node v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))) := by
                  intro h
                  obtain ⟨p1637, p1638, p1639, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy147 : c3 p1016 (node v0 (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585)))))) (node p1016 (node (node p1459 (node p1585 (node p1585 p1585))) (node (node p1459 (node p1585 (node p1585 p1585))) (node p1459 (node p1585 (node p1585 p1585))))))))) := c3_intro p1016 v0 (node p1459 (node p1585 (node p1585 p1585)))
                rw [op_c3 hn145 hn146 hy147]
                show v0 = v0
                rfl
              · rw [op_free hm109 hm122 hm135]
                show v0 = (op (node p1459 (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn148 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn149 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1647, p1648, p1649, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn150 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1650, p1651, p1652, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn148 hn149 hn150]
                show v0 = (op (node p1459 (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn151 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1653, p1654, p1655, p1656, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn152 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1657, p1658, p1659, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn153 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1660, p1661, p1662, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn151 hn152 hn153]
                show v0 = (op (node p1459 (node p1016 (node v1 (node v1 v1)))) (op v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn154 : ¬ c1 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1663, p1664, p1665, p1666, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn155 : ¬ c2 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1667, p1668, p1669, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn156 : ¬ c3 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn154 hn155 hn156]
                show v0 = (op (node p1459 (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                by_cases hm157 : c1 (node p1459 (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))))
                · obtain ⟨p1673, p1674, p1675, p1676, ea157, eb157⟩ := c1_elim hm157
                  have e157_0 : (node (node (node p1673 p1673) (node p1016 (node v1 (node v1 v1)))) p1675) = p1459 := by grind
                  subst e157_0
                  have e157_1 : (node p1016 (node v1 (node v1 v1))) = p1674 := by grind
                  subst e157_1
                  have e157_2 : v0 = p1676 := by grind
                  subst e157_2
                  rw [op_c1 hm157]
                  show v0 = v0
                  rfl
                · have hy158 : c2 (node p1459 (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := c2_intro p1459 (node p1016 (node v1 (node v1 v1))) v0
                  rw [op_c2 hm157 hy158]
                  show v0 = v0
                  rfl
        · rw [op_free hm6 hm57 hm108]
          show v0 = (op (op (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
          by_cases hm159 : c1 (node p1016 v3) (node p1016 (node v1 (node v1 v1)))
          · obtain ⟨p1701, p1702, p1703, p1704, ea159, eb159⟩ := c1_elim hm159
            have e159_0 : v3 = v1 := by grind
            subst e159_0
            have e159_1 : (node (node (node p1701 p1701) v3) p1703) = p1016 := by grind
            subst e159_1
            have e159_2 : v3 = p1702 := by grind
            subst e159_2
            have e159_3 : (node (node (node p1701 p1701) v3) p1703) = p1704 := by grind
            subst e159_3
            rw [op_c1 hm159]
            show v0 = (op (node (node (node p1701 p1701) v3) p1703) (op v0 (op (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (op (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))))
            have hn160 : ¬ c1 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1719, p1720, p1721, p1722, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn161 : ¬ c2 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1723, p1724, p1725, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn162 : ¬ c3 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1726, p1727, p1728, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn160 hn161 hn162]
            show v0 = (op (node (node (node p1701 p1701) v3) p1703) (op v0 (op (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))))
            have hn163 : ¬ c1 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))) := by
              intro h
              obtain ⟨p1729, p1730, p1731, p1732, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn164 : ¬ c2 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))) := by
              intro h
              obtain ⟨p1733, p1734, p1735, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn165 : ¬ c3 (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))) := by
              intro h
              obtain ⟨p1736, p1737, p1738, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn163 hn164 hn165]
            show v0 = (op (node (node (node p1701 p1701) v3) p1703) (op v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))))
            have hn166 : ¬ c1 v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))))) := by
              intro h
              obtain ⟨p1739, p1740, p1741, p1742, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn167 : ¬ c2 v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))))) := by
              intro h
              obtain ⟨p1743, p1744, p1745, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn168 : ¬ c3 v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))))) := by
              intro h
              obtain ⟨p1746, p1747, p1748, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn166 hn167 hn168]
            show v0 = (op (node (node (node p1701 p1701) v3) p1703) (node v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))))
            have hn169 : ¬ c1 (node (node (node p1701 p1701) v3) p1703) (node v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))) := by
              intro h
              obtain ⟨p1749, p1750, p1751, p1752, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn170 : ¬ c2 (node (node (node p1701 p1701) v3) p1703) (node v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))) := by
              intro h
              obtain ⟨p1753, p1754, p1755, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy171 : c3 (node (node (node p1701 p1701) v3) p1703) (node v0 (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3))) (node (node (node (node p1701 p1701) v3) p1703) (node v3 (node v3 v3)))))) := c3_intro (node (node (node p1701 p1701) v3) p1703) v0 v3
            rw [op_c3 hn169 hn170 hy171]
            show v0 = v0
            rfl
          · by_cases hm172 : c2 (node p1016 v3) (node p1016 (node v1 (node v1 v1)))
            · obtain ⟨p1759, p1760, p1761, ea172, eb172⟩ := c2_elim hm172
              have e172_0 : v3 = v1 := by grind
              subst e172_0
              have e172_1 : p1016 = p1759 := by grind
              subst e172_1
              have e172_2 : v3 = p1760 := by grind
              subst e172_2
              have e172_3 : p1016 = p1761 := by grind
              subst e172_3
              rw [op_c2 hm159 hm172]
              show v0 = (op p1016 (op v0 (op (node p1016 (node v3 (node v3 v3))) (op (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))))
              have hn173 : ¬ c1 (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1779, p1780, p1781, p1782, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn174 : ¬ c2 (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1783, p1784, p1785, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn175 : ¬ c3 (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1786, p1787, p1788, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn173 hn174 hn175]
              show v0 = (op p1016 (op v0 (op (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))))
              have hn176 : ¬ c1 (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p1789, p1790, p1791, p1792, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn177 : ¬ c2 (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p1793, p1794, p1795, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn178 : ¬ c3 (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p1796, p1797, p1798, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn176 hn177 hn178]
              show v0 = (op p1016 (op v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))))
              have hn179 : ¬ c1 v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p1799, p1800, p1801, p1802, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn180 : ¬ c2 v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p1803, p1804, p1805, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn181 : ¬ c3 v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p1806, p1807, p1808, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn179 hn180 hn181]
              show v0 = (op p1016 (node v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))))
              have hn182 : ¬ c1 p1016 (node v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))) := by
                intro h
                obtain ⟨p1809, p1810, p1811, p1812, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn183 : ¬ c2 p1016 (node v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))) := by
                intro h
                obtain ⟨p1813, p1814, p1815, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy184 : c3 p1016 (node v0 (node (node p1016 (node v3 (node v3 v3))) (node (node p1016 (node v3 (node v3 v3))) (node p1016 (node v3 (node v3 v3)))))) := c3_intro p1016 v0 v3
              rw [op_c3 hn182 hn183 hy184]
              show v0 = v0
              rfl
            · by_cases hm185 : c3 (node p1016 v3) (node p1016 (node v1 (node v1 v1)))
              · obtain ⟨p1819, p1820, p1821, ea185, eb185⟩ := c3_elim hm185
                have e185_0 : (node (node p1016 v3) (node p1821 (node p1821 p1821))) = v1 := by grind
                subst e185_0
                have e185_1 : (node p1016 v3) = p1819 := by grind
                subst e185_1
                have e185_2 : p1016 = p1820 := by grind
                subst e185_2
                rw [op_c3 hm159 hm172 hm185]
                show v0 = (op p1016 (op v0 (op (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (op (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))))
                have hn186 : ¬ c1 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) := by
                  intro h
                  obtain ⟨p1842, p1843, p1844, p1845, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn187 : ¬ c2 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) := by
                  intro h
                  obtain ⟨p1846, p1847, p1848, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn188 : ¬ c3 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) := by
                  intro h
                  obtain ⟨p1849, p1850, p1851, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn186 hn187 hn188]
                show v0 = (op p1016 (op v0 (op (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))))
                have hn189 : ¬ c1 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))) := by
                  intro h
                  obtain ⟨p1852, p1853, p1854, p1855, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn190 : ¬ c2 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))) := by
                  intro h
                  obtain ⟨p1856, p1857, p1858, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn191 : ¬ c3 (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))) := by
                  intro h
                  obtain ⟨p1859, p1860, p1861, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn189 hn190 hn191]
                show v0 = (op p1016 (op v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))))
                have hn192 : ¬ c1 v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))))) := by
                  intro h
                  obtain ⟨p1862, p1863, p1864, p1865, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn193 : ¬ c2 v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))))) := by
                  intro h
                  obtain ⟨p1866, p1867, p1868, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn194 : ¬ c3 v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))))) := by
                  intro h
                  obtain ⟨p1869, p1870, p1871, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn192 hn193 hn194]
                show v0 = (op p1016 (node v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))))
                have hn195 : ¬ c1 p1016 (node v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))) := by
                  intro h
                  obtain ⟨p1872, p1873, p1874, p1875, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn196 : ¬ c2 p1016 (node v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))) := by
                  intro h
                  obtain ⟨p1876, p1877, p1878, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy197 : c3 p1016 (node v0 (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821)))))) (node p1016 (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node (node p1016 v3) (node p1821 (node p1821 p1821))) (node (node p1016 v3) (node p1821 (node p1821 p1821))))))))) := c3_intro p1016 v0 (node (node p1016 v3) (node p1821 (node p1821 p1821)))
                rw [op_c3 hn195 hn196 hy197]
                show v0 = v0
                rfl
              · rw [op_free hm159 hm172 hm185]
                show v0 = (op (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (op (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn198 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1882, p1883, p1884, p1885, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn199 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1886, p1887, p1888, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn200 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))) := by
                  intro h
                  obtain ⟨p1889, p1890, p1891, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn198 hn199 hn200]
                show v0 = (op (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (op v0 (op (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn201 : ¬ c1 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1892, p1893, p1894, p1895, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn202 : ¬ c2 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1896, p1897, p1898, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn203 : ¬ c3 (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))) := by
                  intro h
                  obtain ⟨p1899, p1900, p1901, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn201 hn202 hn203]
                show v0 = (op (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (op v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn204 : ¬ c1 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1902, p1903, p1904, p1905, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn205 : ¬ c2 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1906, p1907, p1908, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn206 : ¬ c3 v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1))))) := by
                  intro h
                  obtain ⟨p1909, p1910, p1911, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn204 hn205 hn206]
                show v0 = (op (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))))
                have hn207 : ¬ c1 (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := by
                  intro h
                  obtain ⟨p1912, p1913, p1914, p1915, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy208 : c2 (node (node p1016 v3) (node p1016 (node v1 (node v1 v1)))) (node v0 (node (node p1016 (node v1 (node v1 v1))) (node (node p1016 (node v1 (node v1 v1))) (node p1016 (node v1 (node v1 v1)))))) := c2_intro (node p1016 v3) (node p1016 (node v1 (node v1 v1))) v0
                rw [op_c2 hn207 hy208]
                show v0 = v0
                rfl
  · by_cases hm209 : c3 (node v1 v1) v2
    · obtain ⟨p1919, p1920, p1921, ea209, eb209⟩ := c3_elim hm209
      have e209_0 : (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) = v2 := by grind
      subst e209_0
      have e209_1 : (node v1 v1) = p1919 := by grind
      subst e209_1
      rw [op_c3 hn4 hm5 hm209]
      show v0 = (op (op (op p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
      by_cases hm210 : c1 p1920 v3
      · obtain ⟨p1928, p1929, p1930, p1931, ea210, eb210⟩ := c1_elim hm210
        have e210_0 : (node p1931 (node p1929 (node p1929 p1929))) = v3 := by grind
        subst e210_0
        have e210_1 : (node (node (node (node p1928 p1928) p1929) p1930) p1929) = p1920 := by grind
        subst e210_1
        rw [op_c1 hm210]
        show v0 = (op (op p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
        by_cases hm211 : c1 p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
        · obtain ⟨p1939, p1940, p1941, p1942, ea211, eb211⟩ := c1_elim hm211
          have e211_0 : (node (node (node (node p1939 p1939) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p1941) (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p1931 := by grind
          subst e211_0
          have e211_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p1940 := by grind
          subst e211_1
          have e211_2 : (node (node (node (node p1928 p1928) p1929) p1930) p1929) = p1942 := by grind
          subst e211_2
          rw [op_c1 hm211]
          show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
          have hn212 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
            intro h
            obtain ⟨p1950, p1951, p1952, p1953, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn213 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
            intro h
            obtain ⟨p1954, p1955, p1956, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn214 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
            intro h
            obtain ⟨p1957, p1958, p1959, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn212 hn213 hn214]
          show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
          have hn215 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
            intro h
            obtain ⟨p1960, p1961, p1962, p1963, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn216 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
            intro h
            obtain ⟨p1964, p1965, p1966, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn217 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
            intro h
            obtain ⟨p1967, p1968, p1969, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn215 hn216 hn217]
          show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
          have hn218 : ¬ c1 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
            intro h
            obtain ⟨p1970, p1971, p1972, p1973, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn219 : ¬ c2 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
            intro h
            obtain ⟨p1974, p1975, p1976, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn220 : ¬ c3 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
            intro h
            obtain ⟨p1977, p1978, p1979, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn218 hn219 hn220]
          show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
          have hn221 : ¬ c1 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
            intro h
            obtain ⟨p1980, p1981, p1982, p1983, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn222 : ¬ c2 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
            intro h
            obtain ⟨p1984, p1985, p1986, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy223 : c3 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node (node (node (node p1928 p1928) p1929) p1930) p1929) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
          rw [op_c3 hn221 hn222 hy223]
          show v0 = v0
          rfl
        · by_cases hm224 : c2 p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
          · obtain ⟨p1990, p1991, p1992, ea224, eb224⟩ := c2_elim hm224
            have e224_0 : (node p1990 (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p1931 := by grind
            subst e224_0
            have e224_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p1991 := by grind
            subst e224_1
            have e224_2 : (node (node (node (node p1928 p1928) p1929) p1930) p1929) = p1992 := by grind
            subst e224_2
            rw [op_c2 hm211 hm224]
            show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn225 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2003, p2004, p2005, p2006, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn226 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2007, p2008, p2009, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn227 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2010, p2011, p2012, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn225 hn226 hn227]
            show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn228 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2013, p2014, p2015, p2016, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn229 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2017, p2018, p2019, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn230 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2020, p2021, p2022, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn228 hn229 hn230]
            show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn231 : ¬ c1 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2023, p2024, p2025, p2026, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn232 : ¬ c2 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2027, p2028, p2029, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn233 : ¬ c3 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2030, p2031, p2032, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn231 hn232 hn233]
            show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn234 : ¬ c1 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
              intro h
              obtain ⟨p2033, p2034, p2035, p2036, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn235 : ¬ c2 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
              intro h
              obtain ⟨p2037, p2038, p2039, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy236 : c3 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node (node (node (node p1928 p1928) p1929) p1930) p1929) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
            rw [op_c3 hn234 hn235 hy236]
            show v0 = v0
            rfl
          · by_cases hm237 : c3 p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
            · obtain ⟨p2043, p2044, p2045, ea237, eb237⟩ := c3_elim hm237
              have e237_0 : (node v1 v1) = p1931 := by grind
              subst e237_0
              have e237_1 : (node v1 v1) = p2043 := by grind
              subst e237_1
              have e237_2 : (node (node (node (node p1928 p1928) p1929) p1930) p1929) = p2044 := by grind
              subst e237_2
              have e237_3 : p1921 = p2045 := by grind
              subst e237_3
              rw [op_c3 hm211 hm224 hm237]
              show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn238 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2059, p2060, p2061, p2062, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn239 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2063, p2064, p2065, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn240 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2066, p2067, p2068, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn238 hn239 hn240]
              show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn241 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2069, p2070, p2071, p2072, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn242 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2073, p2074, p2075, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn243 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2076, p2077, p2078, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn241 hn242 hn243]
              show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (op v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn244 : ¬ c1 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2079, p2080, p2081, p2082, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn245 : ¬ c2 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2083, p2084, p2085, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn246 : ¬ c3 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2086, p2087, p2088, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn244 hn245 hn246]
              show v0 = (op (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn247 : ¬ c1 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2089, p2090, p2091, p2092, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn248 : ¬ c2 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2093, p2094, p2095, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy249 : c3 (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node (node (node (node p1928 p1928) p1929) p1930) p1929) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
              rw [op_c3 hn247 hn248 hy249]
              show v0 = v0
              rfl
            · rw [op_free hm211 hm224 hm237]
              show v0 = (op (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn250 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2099, p2100, p2101, p2102, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn251 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2103, p2104, p2105, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn252 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2106, p2107, p2108, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn250 hn251 hn252]
              show v0 = (op (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn253 : ¬ c1 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2109, p2110, p2111, p2112, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn254 : ¬ c2 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2113, p2114, p2115, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn255 : ¬ c3 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2116, p2117, p2118, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn253 hn254 hn255]
              show v0 = (op (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn256 : ¬ c1 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2119, p2120, p2121, p2122, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn257 : ¬ c2 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn258 : ¬ c3 v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2126, p2127, p2128, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn256 hn257 hn258]
              show v0 = (op (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              by_cases hm259 : c1 (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))))
              · obtain ⟨p2129, p2130, p2131, p2132, ea259, eb259⟩ := c1_elim hm259
                have e259_0 : (node (node (node p2129 p2129) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) p2131) = p1931 := by grind
                subst e259_0
                have e259_1 : (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) = p2130 := by grind
                subst e259_1
                have e259_2 : v0 = p2132 := by grind
                subst e259_2
                rw [op_c1 hm259]
                show v0 = v0
                rfl
              · have hy260 : c2 (node p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c2_intro p1931 (node (node (node (node (node p1928 p1928) p1929) p1930) p1929) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) v0
                rw [op_c2 hm259 hy260]
                show v0 = v0
                rfl
      · by_cases hm261 : c2 p1920 v3
        · obtain ⟨p2153, p2154, p2155, ea261, eb261⟩ := c2_elim hm261
          have e261_0 : (node p2155 (node p2154 (node p2154 p2154))) = v3 := by grind
          subst e261_0
          have e261_1 : (node p2153 p2154) = p1920 := by grind
          subst e261_1
          rw [op_c2 hm210 hm261]
          show v0 = (op (op p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
          by_cases hm262 : c1 p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
          · obtain ⟨p2166, p2167, p2168, p2169, ea262, eb262⟩ := c1_elim hm262
            have e262_0 : (node (node (node (node p2166 p2166) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2168) (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p2155 := by grind
            subst e262_0
            have e262_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2167 := by grind
            subst e262_1
            have e262_2 : (node p2153 p2154) = p2169 := by grind
            subst e262_2
            rw [op_c1 hm262]
            show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn263 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2181, p2182, p2183, p2184, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn264 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2185, p2186, p2187, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn265 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
              intro h
              obtain ⟨p2188, p2189, p2190, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn263 hn264 hn265]
            show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn266 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2191, p2192, p2193, p2194, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn267 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2195, p2196, p2197, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn268 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
              intro h
              obtain ⟨p2198, p2199, p2200, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn266 hn267 hn268]
            show v0 = (op (node p2153 p2154) (op v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn269 : ¬ c1 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2201, p2202, p2203, p2204, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn270 : ¬ c2 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2205, p2206, p2207, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn271 : ¬ c3 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
              intro h
              obtain ⟨p2208, p2209, p2210, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn269 hn270 hn271]
            show v0 = (op (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            have hn272 : ¬ c1 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
              intro h
              obtain ⟨p2211, p2212, p2213, p2214, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn273 : ¬ c2 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
              intro h
              obtain ⟨p2215, p2216, p2217, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy274 : c3 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node p2153 p2154) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
            rw [op_c3 hn272 hn273 hy274]
            show v0 = v0
            rfl
          · by_cases hm275 : c2 p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
            · obtain ⟨p2221, p2222, p2223, ea275, eb275⟩ := c2_elim hm275
              have e275_0 : (node p2221 (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p2155 := by grind
              subst e275_0
              have e275_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2222 := by grind
              subst e275_1
              have e275_2 : (node p2153 p2154) = p2223 := by grind
              subst e275_2
              rw [op_c2 hm262 hm275]
              show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn276 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2238, p2239, p2240, p2241, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn277 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2242, p2243, p2244, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn278 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2245, p2246, p2247, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn276 hn277 hn278]
              show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn279 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2248, p2249, p2250, p2251, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn280 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2252, p2253, p2254, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn281 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2255, p2256, p2257, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn279 hn280 hn281]
              show v0 = (op (node p2153 p2154) (op v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn282 : ¬ c1 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2258, p2259, p2260, p2261, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn283 : ¬ c2 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2262, p2263, p2264, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn284 : ¬ c3 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2265, p2266, p2267, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn282 hn283 hn284]
              show v0 = (op (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn285 : ¬ c1 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2268, p2269, p2270, p2271, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn286 : ¬ c2 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2272, p2273, p2274, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy287 : c3 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node p2153 p2154) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
              rw [op_c3 hn285 hn286 hy287]
              show v0 = v0
              rfl
            · by_cases hm288 : c3 p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
              · obtain ⟨p2278, p2279, p2280, ea288, eb288⟩ := c3_elim hm288
                have e288_0 : (node v1 v1) = p2155 := by grind
                subst e288_0
                have e288_1 : (node v1 v1) = p2278 := by grind
                subst e288_1
                have e288_2 : (node p2153 p2154) = p2279 := by grind
                subst e288_2
                have e288_3 : p1921 = p2280 := by grind
                subst e288_3
                rw [op_c3 hm262 hm275 hm288]
                show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn289 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2298, p2299, p2300, p2301, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn290 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2302, p2303, p2304, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn291 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2305, p2306, p2307, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn289 hn290 hn291]
                show v0 = (op (node p2153 p2154) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn292 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2308, p2309, p2310, p2311, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn293 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2312, p2313, p2314, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn294 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2315, p2316, p2317, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn292 hn293 hn294]
                show v0 = (op (node p2153 p2154) (op v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn295 : ¬ c1 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2318, p2319, p2320, p2321, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn296 : ¬ c2 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2322, p2323, p2324, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn297 : ¬ c3 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2325, p2326, p2327, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn295 hn296 hn297]
                show v0 = (op (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn298 : ¬ c1 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2328, p2329, p2330, p2331, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn299 : ¬ c2 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2332, p2333, p2334, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy300 : c3 (node p2153 p2154) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node p2153 p2154) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
                rw [op_c3 hn298 hn299 hy300]
                show v0 = v0
                rfl
              · rw [op_free hm262 hm275 hm288]
                show v0 = (op (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn301 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2338, p2339, p2340, p2341, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn302 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2342, p2343, p2344, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn303 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2345, p2346, p2347, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn301 hn302 hn303]
                show v0 = (op (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn304 : ¬ c1 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2348, p2349, p2350, p2351, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn305 : ¬ c2 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2352, p2353, p2354, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn306 : ¬ c3 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2355, p2356, p2357, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn304 hn305 hn306]
                show v0 = (op (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn307 : ¬ c1 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2358, p2359, p2360, p2361, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn308 : ¬ c2 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2362, p2363, p2364, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn309 : ¬ c3 v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2365, p2366, p2367, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn307 hn308 hn309]
                show v0 = (op (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                by_cases hm310 : c1 (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))))
                · obtain ⟨p2368, p2369, p2370, p2371, ea310, eb310⟩ := c1_elim hm310
                  have e310_0 : (node (node (node p2368 p2368) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) p2370) = p2155 := by grind
                  subst e310_0
                  have e310_1 : (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) = p2369 := by grind
                  subst e310_1
                  have e310_2 : v0 = p2371 := by grind
                  subst e310_2
                  rw [op_c1 hm310]
                  show v0 = v0
                  rfl
                · have hy311 : c2 (node p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c2_intro p2155 (node (node p2153 p2154) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) v0
                  rw [op_c2 hm310 hy311]
                  show v0 = v0
                  rfl
        · by_cases hm312 : c3 p1920 v3
          · obtain ⟨p2396, p2397, p2398, ea312, eb312⟩ := c3_elim hm312
            have e312_0 : (node p2397 (node (node p1920 (node p2398 (node p2398 p2398))) (node (node p1920 (node p2398 (node p2398 p2398))) (node p1920 (node p2398 (node p2398 p2398)))))) = v3 := by grind
            subst e312_0
            have e312_1 : p1920 = p2396 := by grind
            subst e312_1
            rw [op_c3 hm210 hm261 hm312]
            show v0 = (op (op p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            by_cases hm313 : c1 p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
            · obtain ⟨p2412, p2413, p2414, p2415, ea313, eb313⟩ := c1_elim hm313
              have e313_0 : (node (node (node (node p2412 p2412) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2414) (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p2397 := by grind
              subst e313_0
              have e313_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2413 := by grind
              subst e313_1
              have e313_2 : p1920 = p2415 := by grind
              subst e313_2
              rw [op_c1 hm313]
              show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn314 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2430, p2431, p2432, p2433, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn315 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2434, p2435, p2436, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn316 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2437, p2438, p2439, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn314 hn315 hn316]
              show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn317 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2440, p2441, p2442, p2443, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn318 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2444, p2445, p2446, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn319 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2447, p2448, p2449, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn317 hn318 hn319]
              show v0 = (op p1920 (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn320 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2450, p2451, p2452, p2453, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn321 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2454, p2455, p2456, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn322 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2457, p2458, p2459, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn320 hn321 hn322]
              show v0 = (op p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn323 : ¬ c1 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2460, p2461, p2462, p2463, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn324 : ¬ c2 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2464, p2465, p2466, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy325 : c3 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro p1920 v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
              rw [op_c3 hn323 hn324 hy325]
              show v0 = v0
              rfl
            · by_cases hm326 : c2 p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
              · obtain ⟨p2470, p2471, p2472, ea326, eb326⟩ := c2_elim hm326
                have e326_0 : (node p2470 (node (node v1 v1) (node p1921 (node p1921 p1921)))) = p2397 := by grind
                subst e326_0
                have e326_1 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2471 := by grind
                subst e326_1
                have e326_2 : p1920 = p2472 := by grind
                subst e326_2
                rw [op_c2 hm313 hm326]
                show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn327 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2490, p2491, p2492, p2493, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn328 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2494, p2495, p2496, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn329 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2497, p2498, p2499, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn327 hn328 hn329]
                show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn330 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2500, p2501, p2502, p2503, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn331 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2504, p2505, p2506, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn332 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2507, p2508, p2509, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn330 hn331 hn332]
                show v0 = (op p1920 (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn333 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2510, p2511, p2512, p2513, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn334 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2514, p2515, p2516, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn335 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2517, p2518, p2519, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn333 hn334 hn335]
                show v0 = (op p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn336 : ¬ c1 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2520, p2521, p2522, p2523, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn337 : ¬ c2 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2524, p2525, p2526, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy338 : c3 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro p1920 v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
                rw [op_c3 hn336 hn337 hy338]
                show v0 = v0
                rfl
              · by_cases hm339 : c3 p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
                · obtain ⟨p2530, p2531, p2532, ea339, eb339⟩ := c3_elim hm339
                  have e339_0 : (node v1 v1) = p2397 := by grind
                  subst e339_0
                  have e339_1 : (node v1 v1) = p2530 := by grind
                  subst e339_1
                  have e339_2 : p1920 = p2531 := by grind
                  subst e339_2
                  have e339_3 : p1921 = p2532 := by grind
                  subst e339_3
                  rw [op_c3 hm313 hm326 hm339]
                  show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn340 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2553, p2554, p2555, p2556, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn341 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2557, p2558, p2559, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn342 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2560, p2561, p2562, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn340 hn341 hn342]
                  show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn343 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2563, p2564, p2565, p2566, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn344 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2567, p2568, p2569, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn345 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2570, p2571, p2572, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn343 hn344 hn345]
                  show v0 = (op p1920 (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn346 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2573, p2574, p2575, p2576, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn347 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2577, p2578, p2579, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn348 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2580, p2581, p2582, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn346 hn347 hn348]
                  show v0 = (op p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn349 : ¬ c1 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                    intro h
                    obtain ⟨p2583, p2584, p2585, p2586, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn350 : ¬ c2 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                    intro h
                    obtain ⟨p2587, p2588, p2589, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy351 : c3 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro p1920 v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
                  rw [op_c3 hn349 hn350 hy351]
                  show v0 = v0
                  rfl
                · rw [op_free hm313 hm326 hm339]
                  show v0 = (op (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn352 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2593, p2594, p2595, p2596, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn353 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2597, p2598, p2599, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn354 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2600, p2601, p2602, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn352 hn353 hn354]
                  show v0 = (op (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn355 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2603, p2604, p2605, p2606, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn356 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2607, p2608, p2609, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn357 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2610, p2611, p2612, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn355 hn356 hn357]
                  show v0 = (op (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn358 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2613, p2614, p2615, p2616, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn359 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2617, p2618, p2619, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn360 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2620, p2621, p2622, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn358 hn359 hn360]
                  show v0 = (op (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  by_cases hm361 : c1 (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))))
                  · obtain ⟨p2623, p2624, p2625, p2626, ea361, eb361⟩ := c1_elim hm361
                    have e361_0 : (node (node (node p2623 p2623) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) p2625) = p2397 := by grind
                    subst e361_0
                    have e361_1 : (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) = p2624 := by grind
                    subst e361_1
                    have e361_2 : v0 = p2626 := by grind
                    subst e361_2
                    rw [op_c1 hm361]
                    show v0 = v0
                    rfl
                  · have hy362 : c2 (node p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c2_intro p2397 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) v0
                    rw [op_c2 hm361 hy362]
                    show v0 = v0
                    rfl
          · rw [op_free hm210 hm261 hm312]
            show v0 = (op (op (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
            by_cases hm363 : c1 (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
            · obtain ⟨p2654, p2655, p2656, p2657, ea363, eb363⟩ := c1_elim hm363
              have e363_0 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = v3 := by grind
              subst e363_0
              have e363_1 : (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) = p1920 := by grind
              subst e363_1
              have e363_2 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2655 := by grind
              subst e363_2
              have e363_3 : (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) = p2657 := by grind
              subst e363_3
              rw [op_c1 hm363]
              show v0 = (op (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (op v0 (op (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn364 : ¬ c1 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2675, p2676, p2677, p2678, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn365 : ¬ c2 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2679, p2680, p2681, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn366 : ¬ c3 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                intro h
                obtain ⟨p2682, p2683, p2684, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn364 hn365 hn366]
              show v0 = (op (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (op v0 (op (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn367 : ¬ c1 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2685, p2686, p2687, p2688, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn368 : ¬ c2 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2689, p2690, p2691, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn369 : ¬ c3 (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                intro h
                obtain ⟨p2692, p2693, p2694, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn367 hn368 hn369]
              show v0 = (op (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (op v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn370 : ¬ c1 v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2695, p2696, p2697, p2698, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn371 : ¬ c2 v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2699, p2700, p2701, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn372 : ¬ c3 v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                intro h
                obtain ⟨p2702, p2703, p2704, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn370 hn371 hn372]
              show v0 = (op (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
              have hn373 : ¬ c1 (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2705, p2706, p2707, p2708, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn374 : ¬ c2 (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                intro h
                obtain ⟨p2709, p2710, p2711, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy375 : c3 (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node v0 (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro (node (node (node p2654 p2654) (node (node v1 v1) (node p1921 (node p1921 p1921)))) p2656) v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
              rw [op_c3 hn373 hn374 hy375]
              show v0 = v0
              rfl
            · by_cases hm376 : c2 (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
              · obtain ⟨p2715, p2716, p2717, ea376, eb376⟩ := c2_elim hm376
                have e376_0 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = v3 := by grind
                subst e376_0
                have e376_1 : p1920 = p2715 := by grind
                subst e376_1
                have e376_2 : (node (node v1 v1) (node p1921 (node p1921 p1921))) = p2716 := by grind
                subst e376_2
                have e376_3 : p1920 = p2717 := by grind
                subst e376_3
                rw [op_c2 hm363 hm376]
                show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn377 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2738, p2739, p2740, p2741, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn378 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2742, p2743, p2744, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn379 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                  intro h
                  obtain ⟨p2745, p2746, p2747, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn377 hn378 hn379]
                show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn380 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2748, p2749, p2750, p2751, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn381 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2752, p2753, p2754, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn382 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                  intro h
                  obtain ⟨p2755, p2756, p2757, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn380 hn381 hn382]
                show v0 = (op p1920 (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn383 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2758, p2759, p2760, p2761, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn384 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2762, p2763, p2764, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn385 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                  intro h
                  obtain ⟨p2765, p2766, p2767, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn383 hn384 hn385]
                show v0 = (op p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                have hn386 : ¬ c1 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2768, p2769, p2770, p2771, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn387 : ¬ c2 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                  intro h
                  obtain ⟨p2772, p2773, p2774, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy388 : c3 p1920 (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c3_intro p1920 v0 (node (node v1 v1) (node p1921 (node p1921 p1921)))
                rw [op_c3 hn386 hn387 hy388]
                show v0 = v0
                rfl
              · by_cases hm389 : c3 (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))
                · obtain ⟨p2778, p2779, p2780, ea389, eb389⟩ := c3_elim hm389
                  have e389_0 : p1920 = v1 := by grind
                  subst e389_0
                  have e389_1 : p1920 = v3 := by grind
                  subst e389_1
                  have e389_2 : (node p1920 p1920) = p2778 := by grind
                  subst e389_2
                  have e389_3 : p1920 = p2779 := by grind
                  subst e389_3
                  have e389_4 : p1921 = p2780 := by grind
                  subst e389_4
                  rw [op_c3 hm363 hm376 hm389]
                  show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))))
                  have hn390 : ¬ c1 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2804, p2805, p2806, p2807, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn391 : ¬ c2 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2808, p2809, p2810, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn392 : ¬ c3 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2811, p2812, p2813, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn390 hn391 hn392]
                  show v0 = (op p1920 (op v0 (op (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))))
                  have hn393 : ¬ c1 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2814, p2815, p2816, p2817, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn394 : ¬ c2 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2818, p2819, p2820, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn395 : ¬ c3 (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2821, p2822, p2823, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn393 hn394 hn395]
                  show v0 = (op p1920 (op v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))))
                  have hn396 : ¬ c1 v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2824, p2825, p2826, p2827, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn397 : ¬ c2 v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2828, p2829, p2830, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn398 : ¬ c3 v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2831, p2832, p2833, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn396 hn397 hn398]
                  show v0 = (op p1920 (node v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))))
                  have hn399 : ¬ c1 p1920 (node v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))) := by
                    intro h
                    obtain ⟨p2834, p2835, p2836, p2837, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn400 : ¬ c2 p1920 (node v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))) := by
                    intro h
                    obtain ⟨p2838, p2839, p2840, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy401 : c3 p1920 (node v0 (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node (node p1920 p1920) (node p1921 (node p1921 p1921))) (node (node p1920 p1920) (node p1921 (node p1921 p1921))))))))) := c3_intro p1920 v0 (node (node p1920 p1920) (node p1921 (node p1921 p1921)))
                  rw [op_c3 hn399 hn400 hy401]
                  show v0 = v0
                  rfl
                · rw [op_free hm363 hm376 hm389]
                  show v0 = (op (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn402 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2844, p2845, p2846, p2847, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn403 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2848, p2849, p2850, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn404 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) := by
                    intro h
                    obtain ⟨p2851, p2852, p2853, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn402 hn403 hn404]
                  show v0 = (op (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (op (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn405 : ¬ c1 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2854, p2855, p2856, p2857, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn406 : ¬ c2 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2858, p2859, p2860, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn407 : ¬ c3 (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) := by
                    intro h
                    obtain ⟨p2861, p2862, p2863, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn405 hn406 hn407]
                  show v0 = (op (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (op v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn408 : ¬ c1 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2864, p2865, p2866, p2867, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn409 : ¬ c2 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2868, p2869, p2870, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn410 : ¬ c3 v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))))) := by
                    intro h
                    obtain ⟨p2871, p2872, p2873, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn408 hn409 hn410]
                  show v0 = (op (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))))
                  have hn411 : ¬ c1 (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := by
                    intro h
                    obtain ⟨p2874, p2875, p2876, p2877, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy412 : c2 (node (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))) (node v0 (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921))))))))) := c2_intro (node p1920 v3) (node p1920 (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node (node v1 v1) (node p1921 (node p1921 p1921))) (node (node v1 v1) (node p1921 (node p1921 p1921)))))) v0
                  rw [op_c2 hn411 hy412]
                  show v0 = v0
                  rfl
    · rw [op_free hn4 hm5 hm209]
      show v0 = (op (op (op (node (node v1 v1) v2) v3) v2) (op v0 (op v2 (op v2 v2))))
      by_cases hm413 : c1 (node (node v1 v1) v2) v3
      · obtain ⟨p2881, p2882, p2883, p2884, ea413, eb413⟩ := c1_elim hm413
        have e413_0 : (node (node p2881 p2881) v2) = v1 := by grind
        subst e413_0
        have e413_1 : (node p2884 (node v2 (node v2 v2))) = v3 := by grind
        subst e413_1
        have e413_2 : v2 = p2882 := by grind
        subst e413_2
        have e413_3 : (node (node p2881 p2881) v2) = p2883 := by grind
        subst e413_3
        rw [op_c1 hm413]
        show v0 = (op (op p2884 v2) (op v0 (op v2 (op v2 v2))))
        by_cases hm414 : c1 p2884 v2
        · obtain ⟨p2895, p2896, p2897, p2898, ea414, eb414⟩ := c1_elim hm414
          have e414_0 : (node p2898 (node p2896 (node p2896 p2896))) = v2 := by grind
          subst e414_0
          have e414_1 : (node (node (node (node p2895 p2895) p2896) p2897) p2896) = p2884 := by grind
          subst e414_1
          rw [op_c1 hm414]
          show v0 = (op p2898 (op v0 (op (node p2898 (node p2896 (node p2896 p2896))) (op (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))))
          have hn415 : ¬ c1 (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))) := by
            intro h
            obtain ⟨p2909, p2910, p2911, p2912, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn416 : ¬ c2 (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))) := by
            intro h
            obtain ⟨p2913, p2914, p2915, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn417 : ¬ c3 (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))) := by
            intro h
            obtain ⟨p2916, p2917, p2918, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn415 hn416 hn417]
          show v0 = (op p2898 (op v0 (op (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))))
          have hn418 : ¬ c1 (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))) := by
            intro h
            obtain ⟨p2919, p2920, p2921, p2922, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn419 : ¬ c2 (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))) := by
            intro h
            obtain ⟨p2923, p2924, p2925, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn420 : ¬ c3 (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))) := by
            intro h
            obtain ⟨p2926, p2927, p2928, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn418 hn419 hn420]
          show v0 = (op p2898 (op v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))))
          have hn421 : ¬ c1 v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))))) := by
            intro h
            obtain ⟨p2929, p2930, p2931, p2932, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn422 : ¬ c2 v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))))) := by
            intro h
            obtain ⟨p2933, p2934, p2935, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn423 : ¬ c3 v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896))))) := by
            intro h
            obtain ⟨p2936, p2937, p2938, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn421 hn422 hn423]
          show v0 = (op p2898 (node v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))))
          have hn424 : ¬ c1 p2898 (node v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))) := by
            intro h
            obtain ⟨p2939, p2940, p2941, p2942, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn425 : ¬ c2 p2898 (node v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))) := by
            intro h
            obtain ⟨p2943, p2944, p2945, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy426 : c3 p2898 (node v0 (node (node p2898 (node p2896 (node p2896 p2896))) (node (node p2898 (node p2896 (node p2896 p2896))) (node p2898 (node p2896 (node p2896 p2896)))))) := c3_intro p2898 v0 p2896
          rw [op_c3 hn424 hn425 hy426]
          show v0 = v0
          rfl
        · by_cases hm427 : c2 p2884 v2
          · obtain ⟨p2949, p2950, p2951, ea427, eb427⟩ := c2_elim hm427
            have e427_0 : (node p2951 (node p2950 (node p2950 p2950))) = v2 := by grind
            subst e427_0
            have e427_1 : (node p2949 p2950) = p2884 := by grind
            subst e427_1
            rw [op_c2 hm414 hm427]
            show v0 = (op p2951 (op v0 (op (node p2951 (node p2950 (node p2950 p2950))) (op (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))))
            have hn428 : ¬ c1 (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))) := by
              intro h
              obtain ⟨p2965, p2966, p2967, p2968, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn429 : ¬ c2 (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))) := by
              intro h
              obtain ⟨p2969, p2970, p2971, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn430 : ¬ c3 (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))) := by
              intro h
              obtain ⟨p2972, p2973, p2974, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn428 hn429 hn430]
            show v0 = (op p2951 (op v0 (op (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))))
            have hn431 : ¬ c1 (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))) := by
              intro h
              obtain ⟨p2975, p2976, p2977, p2978, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn432 : ¬ c2 (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))) := by
              intro h
              obtain ⟨p2979, p2980, p2981, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn433 : ¬ c3 (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))) := by
              intro h
              obtain ⟨p2982, p2983, p2984, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn431 hn432 hn433]
            show v0 = (op p2951 (op v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))))
            have hn434 : ¬ c1 v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))))) := by
              intro h
              obtain ⟨p2985, p2986, p2987, p2988, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn435 : ¬ c2 v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))))) := by
              intro h
              obtain ⟨p2989, p2990, p2991, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn436 : ¬ c3 v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950))))) := by
              intro h
              obtain ⟨p2992, p2993, p2994, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn434 hn435 hn436]
            show v0 = (op p2951 (node v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))))
            have hn437 : ¬ c1 p2951 (node v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))) := by
              intro h
              obtain ⟨p2995, p2996, p2997, p2998, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn438 : ¬ c2 p2951 (node v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))) := by
              intro h
              obtain ⟨p2999, p3000, p3001, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy439 : c3 p2951 (node v0 (node (node p2951 (node p2950 (node p2950 p2950))) (node (node p2951 (node p2950 (node p2950 p2950))) (node p2951 (node p2950 (node p2950 p2950)))))) := c3_intro p2951 v0 p2950
            rw [op_c3 hn437 hn438 hy439]
            show v0 = v0
            rfl
          · by_cases hm440 : c3 p2884 v2
            · obtain ⟨p3005, p3006, p3007, ea440, eb440⟩ := c3_elim hm440
              have e440_0 : (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) = v2 := by grind
              subst e440_0
              have e440_1 : p2884 = p3005 := by grind
              subst e440_1
              rw [op_c3 hm414 hm427 hm440]
              show v0 = (op p3006 (op v0 (op (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (op (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))))
              have hn441 : ¬ c1 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) := by
                intro h
                obtain ⟨p3024, p3025, p3026, p3027, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn442 : ¬ c2 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) := by
                intro h
                obtain ⟨p3028, p3029, p3030, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn443 : ¬ c3 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) := by
                intro h
                obtain ⟨p3031, p3032, p3033, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn441 hn442 hn443]
              show v0 = (op p3006 (op v0 (op (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))))
              have hn444 : ¬ c1 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))) := by
                intro h
                obtain ⟨p3034, p3035, p3036, p3037, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn445 : ¬ c2 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))) := by
                intro h
                obtain ⟨p3038, p3039, p3040, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn446 : ¬ c3 (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))) := by
                intro h
                obtain ⟨p3041, p3042, p3043, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn444 hn445 hn446]
              show v0 = (op p3006 (op v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))))
              have hn447 : ¬ c1 v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))))) := by
                intro h
                obtain ⟨p3044, p3045, p3046, p3047, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn448 : ¬ c2 v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))))) := by
                intro h
                obtain ⟨p3048, p3049, p3050, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn449 : ¬ c3 v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))))) := by
                intro h
                obtain ⟨p3051, p3052, p3053, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn447 hn448 hn449]
              show v0 = (op p3006 (node v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))))
              have hn450 : ¬ c1 p3006 (node v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))) := by
                intro h
                obtain ⟨p3054, p3055, p3056, p3057, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn451 : ¬ c2 p3006 (node v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))) := by
                intro h
                obtain ⟨p3058, p3059, p3060, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy452 : c3 p3006 (node v0 (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007)))))) (node p3006 (node (node p2884 (node p3007 (node p3007 p3007))) (node (node p2884 (node p3007 (node p3007 p3007))) (node p2884 (node p3007 (node p3007 p3007))))))))) := c3_intro p3006 v0 (node p2884 (node p3007 (node p3007 p3007)))
              rw [op_c3 hn450 hn451 hy452]
              show v0 = v0
              rfl
            · rw [op_free hm414 hm427 hm440]
              show v0 = (op (node p2884 v2) (op v0 (op v2 (op v2 v2))))
              have hn453 : ¬ c1 v2 v2 := by
                intro h
                obtain ⟨p3064, p3065, p3066, p3067, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn454 : ¬ c2 v2 v2 := by
                intro h
                obtain ⟨p3068, p3069, p3070, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn455 : ¬ c3 v2 v2 := by
                intro h
                obtain ⟨p3071, p3072, p3073, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn453 hn454 hn455]
              show v0 = (op (node p2884 v2) (op v0 (op v2 (node v2 v2))))
              have hn456 : ¬ c1 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3074, p3075, p3076, p3077, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn457 : ¬ c2 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3078, p3079, p3080, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn458 : ¬ c3 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3081, p3082, p3083, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn456 hn457 hn458]
              show v0 = (op (node p2884 v2) (op v0 (node v2 (node v2 v2))))
              have hn459 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3084, p3085, p3086, p3087, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn460 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3088, p3089, p3090, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn461 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3091, p3092, p3093, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn459 hn460 hn461]
              show v0 = (op (node p2884 v2) (node v0 (node v2 (node v2 v2))))
              by_cases hm462 : c1 (node p2884 v2) (node v0 (node v2 (node v2 v2)))
              · obtain ⟨p3094, p3095, p3096, p3097, ea462, eb462⟩ := c1_elim hm462
                have e462_0 : (node (node (node p3094 p3094) v2) p3096) = p2884 := by grind
                subst e462_0
                have e462_1 : v2 = p3095 := by grind
                subst e462_1
                have e462_2 : v0 = p3097 := by grind
                subst e462_2
                rw [op_c1 hm462]
                show v0 = v0
                rfl
              · have hy463 : c2 (node p2884 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p2884 v2 v0
                rw [op_c2 hm462 hy463]
                show v0 = v0
                rfl
      · by_cases hm464 : c2 (node (node v1 v1) v2) v3
        · obtain ⟨p3121, p3122, p3123, ea464, eb464⟩ := c2_elim hm464
          have e464_0 : (node p3123 (node v2 (node v2 v2))) = v3 := by grind
          subst e464_0
          have e464_1 : (node v1 v1) = p3121 := by grind
          subst e464_1
          have e464_2 : v2 = p3122 := by grind
          subst e464_2
          rw [op_c2 hm413 hm464]
          show v0 = (op (op p3123 v2) (op v0 (op v2 (op v2 v2))))
          by_cases hm465 : c1 p3123 v2
          · obtain ⟨p3137, p3138, p3139, p3140, ea465, eb465⟩ := c1_elim hm465
            have e465_0 : (node p3140 (node p3138 (node p3138 p3138))) = v2 := by grind
            subst e465_0
            have e465_1 : (node (node (node (node p3137 p3137) p3138) p3139) p3138) = p3123 := by grind
            subst e465_1
            rw [op_c1 hm465]
            show v0 = (op p3140 (op v0 (op (node p3140 (node p3138 (node p3138 p3138))) (op (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))))
            have hn466 : ¬ c1 (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))) := by
              intro h
              obtain ⟨p3155, p3156, p3157, p3158, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn467 : ¬ c2 (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))) := by
              intro h
              obtain ⟨p3159, p3160, p3161, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn468 : ¬ c3 (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))) := by
              intro h
              obtain ⟨p3162, p3163, p3164, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn466 hn467 hn468]
            show v0 = (op p3140 (op v0 (op (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))))
            have hn469 : ¬ c1 (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))) := by
              intro h
              obtain ⟨p3165, p3166, p3167, p3168, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn470 : ¬ c2 (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))) := by
              intro h
              obtain ⟨p3169, p3170, p3171, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn471 : ¬ c3 (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))) := by
              intro h
              obtain ⟨p3172, p3173, p3174, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn469 hn470 hn471]
            show v0 = (op p3140 (op v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))))
            have hn472 : ¬ c1 v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))))) := by
              intro h
              obtain ⟨p3175, p3176, p3177, p3178, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn473 : ¬ c2 v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))))) := by
              intro h
              obtain ⟨p3179, p3180, p3181, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn474 : ¬ c3 v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138))))) := by
              intro h
              obtain ⟨p3182, p3183, p3184, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn472 hn473 hn474]
            show v0 = (op p3140 (node v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))))
            have hn475 : ¬ c1 p3140 (node v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))) := by
              intro h
              obtain ⟨p3185, p3186, p3187, p3188, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn476 : ¬ c2 p3140 (node v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))) := by
              intro h
              obtain ⟨p3189, p3190, p3191, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy477 : c3 p3140 (node v0 (node (node p3140 (node p3138 (node p3138 p3138))) (node (node p3140 (node p3138 (node p3138 p3138))) (node p3140 (node p3138 (node p3138 p3138)))))) := c3_intro p3140 v0 p3138
            rw [op_c3 hn475 hn476 hy477]
            show v0 = v0
            rfl
          · by_cases hm478 : c2 p3123 v2
            · obtain ⟨p3195, p3196, p3197, ea478, eb478⟩ := c2_elim hm478
              have e478_0 : (node p3197 (node p3196 (node p3196 p3196))) = v2 := by grind
              subst e478_0
              have e478_1 : (node p3195 p3196) = p3123 := by grind
              subst e478_1
              rw [op_c2 hm465 hm478]
              show v0 = (op p3197 (op v0 (op (node p3197 (node p3196 (node p3196 p3196))) (op (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))))
              have hn479 : ¬ c1 (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))) := by
                intro h
                obtain ⟨p3215, p3216, p3217, p3218, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn480 : ¬ c2 (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))) := by
                intro h
                obtain ⟨p3219, p3220, p3221, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn481 : ¬ c3 (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))) := by
                intro h
                obtain ⟨p3222, p3223, p3224, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn479 hn480 hn481]
              show v0 = (op p3197 (op v0 (op (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))))
              have hn482 : ¬ c1 (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))) := by
                intro h
                obtain ⟨p3225, p3226, p3227, p3228, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn483 : ¬ c2 (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))) := by
                intro h
                obtain ⟨p3229, p3230, p3231, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn484 : ¬ c3 (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))) := by
                intro h
                obtain ⟨p3232, p3233, p3234, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn482 hn483 hn484]
              show v0 = (op p3197 (op v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))))
              have hn485 : ¬ c1 v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))))) := by
                intro h
                obtain ⟨p3235, p3236, p3237, p3238, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn486 : ¬ c2 v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))))) := by
                intro h
                obtain ⟨p3239, p3240, p3241, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn487 : ¬ c3 v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196))))) := by
                intro h
                obtain ⟨p3242, p3243, p3244, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn485 hn486 hn487]
              show v0 = (op p3197 (node v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))))
              have hn488 : ¬ c1 p3197 (node v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))) := by
                intro h
                obtain ⟨p3245, p3246, p3247, p3248, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn489 : ¬ c2 p3197 (node v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))) := by
                intro h
                obtain ⟨p3249, p3250, p3251, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy490 : c3 p3197 (node v0 (node (node p3197 (node p3196 (node p3196 p3196))) (node (node p3197 (node p3196 (node p3196 p3196))) (node p3197 (node p3196 (node p3196 p3196)))))) := c3_intro p3197 v0 p3196
              rw [op_c3 hn488 hn489 hy490]
              show v0 = v0
              rfl
            · by_cases hm491 : c3 p3123 v2
              · obtain ⟨p3255, p3256, p3257, ea491, eb491⟩ := c3_elim hm491
                have e491_0 : (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) = v2 := by grind
                subst e491_0
                have e491_1 : p3123 = p3255 := by grind
                subst e491_1
                rw [op_c3 hm465 hm478 hm491]
                show v0 = (op p3256 (op v0 (op (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (op (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))))
                have hn492 : ¬ c1 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) := by
                  intro h
                  obtain ⟨p3278, p3279, p3280, p3281, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn493 : ¬ c2 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) := by
                  intro h
                  obtain ⟨p3282, p3283, p3284, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn494 : ¬ c3 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) := by
                  intro h
                  obtain ⟨p3285, p3286, p3287, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn492 hn493 hn494]
                show v0 = (op p3256 (op v0 (op (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))))
                have hn495 : ¬ c1 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))) := by
                  intro h
                  obtain ⟨p3288, p3289, p3290, p3291, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn496 : ¬ c2 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))) := by
                  intro h
                  obtain ⟨p3292, p3293, p3294, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn497 : ¬ c3 (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))) := by
                  intro h
                  obtain ⟨p3295, p3296, p3297, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn495 hn496 hn497]
                show v0 = (op p3256 (op v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))))
                have hn498 : ¬ c1 v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))))) := by
                  intro h
                  obtain ⟨p3298, p3299, p3300, p3301, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn499 : ¬ c2 v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))))) := by
                  intro h
                  obtain ⟨p3302, p3303, p3304, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn500 : ¬ c3 v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))))) := by
                  intro h
                  obtain ⟨p3305, p3306, p3307, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn498 hn499 hn500]
                show v0 = (op p3256 (node v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))))
                have hn501 : ¬ c1 p3256 (node v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))) := by
                  intro h
                  obtain ⟨p3308, p3309, p3310, p3311, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn502 : ¬ c2 p3256 (node v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))) := by
                  intro h
                  obtain ⟨p3312, p3313, p3314, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy503 : c3 p3256 (node v0 (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257)))))) (node p3256 (node (node p3123 (node p3257 (node p3257 p3257))) (node (node p3123 (node p3257 (node p3257 p3257))) (node p3123 (node p3257 (node p3257 p3257))))))))) := c3_intro p3256 v0 (node p3123 (node p3257 (node p3257 p3257)))
                rw [op_c3 hn501 hn502 hy503]
                show v0 = v0
                rfl
              · rw [op_free hm465 hm478 hm491]
                show v0 = (op (node p3123 v2) (op v0 (op v2 (op v2 v2))))
                have hn504 : ¬ c1 v2 v2 := by
                  intro h
                  obtain ⟨p3318, p3319, p3320, p3321, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn505 : ¬ c2 v2 v2 := by
                  intro h
                  obtain ⟨p3322, p3323, p3324, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn506 : ¬ c3 v2 v2 := by
                  intro h
                  obtain ⟨p3325, p3326, p3327, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn504 hn505 hn506]
                show v0 = (op (node p3123 v2) (op v0 (op v2 (node v2 v2))))
                have hn507 : ¬ c1 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p3328, p3329, p3330, p3331, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn508 : ¬ c2 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p3332, p3333, p3334, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn509 : ¬ c3 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p3335, p3336, p3337, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn507 hn508 hn509]
                show v0 = (op (node p3123 v2) (op v0 (node v2 (node v2 v2))))
                have hn510 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p3338, p3339, p3340, p3341, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn511 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p3342, p3343, p3344, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn512 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p3345, p3346, p3347, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn510 hn511 hn512]
                show v0 = (op (node p3123 v2) (node v0 (node v2 (node v2 v2))))
                by_cases hm513 : c1 (node p3123 v2) (node v0 (node v2 (node v2 v2)))
                · obtain ⟨p3348, p3349, p3350, p3351, ea513, eb513⟩ := c1_elim hm513
                  have e513_0 : (node (node (node p3348 p3348) v2) p3350) = p3123 := by grind
                  subst e513_0
                  have e513_1 : v2 = p3349 := by grind
                  subst e513_1
                  have e513_2 : v0 = p3351 := by grind
                  subst e513_2
                  rw [op_c1 hm513]
                  show v0 = v0
                  rfl
                · have hy514 : c2 (node p3123 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p3123 v2 v0
                  rw [op_c2 hm513 hy514]
                  show v0 = v0
                  rfl
        · by_cases hm515 : c3 (node (node v1 v1) v2) v3
          · obtain ⟨p3379, p3380, p3381, ea515, eb515⟩ := c3_elim hm515
            have e515_0 : (node p3380 (node (node (node (node v1 v1) v2) (node p3381 (node p3381 p3381))) (node (node (node (node v1 v1) v2) (node p3381 (node p3381 p3381))) (node (node (node v1 v1) v2) (node p3381 (node p3381 p3381)))))) = v3 := by grind
            subst e515_0
            have e515_1 : (node (node v1 v1) v2) = p3379 := by grind
            subst e515_1
            rw [op_c3 hm413 hm464 hm515]
            show v0 = (op (op p3380 v2) (op v0 (op v2 (op v2 v2))))
            by_cases hm516 : c1 p3380 v2
            · obtain ⟨p3398, p3399, p3400, p3401, ea516, eb516⟩ := c1_elim hm516
              have e516_0 : (node p3401 (node p3399 (node p3399 p3399))) = v2 := by grind
              subst e516_0
              have e516_1 : (node (node (node (node p3398 p3398) p3399) p3400) p3399) = p3380 := by grind
              subst e516_1
              rw [op_c1 hm516]
              show v0 = (op p3401 (op v0 (op (node p3401 (node p3399 (node p3399 p3399))) (op (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))))
              have hn517 : ¬ c1 (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))) := by
                intro h
                obtain ⟨p3419, p3420, p3421, p3422, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn518 : ¬ c2 (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))) := by
                intro h
                obtain ⟨p3423, p3424, p3425, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn519 : ¬ c3 (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))) := by
                intro h
                obtain ⟨p3426, p3427, p3428, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn517 hn518 hn519]
              show v0 = (op p3401 (op v0 (op (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))))
              have hn520 : ¬ c1 (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))) := by
                intro h
                obtain ⟨p3429, p3430, p3431, p3432, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn521 : ¬ c2 (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))) := by
                intro h
                obtain ⟨p3433, p3434, p3435, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn522 : ¬ c3 (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))) := by
                intro h
                obtain ⟨p3436, p3437, p3438, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn520 hn521 hn522]
              show v0 = (op p3401 (op v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))))
              have hn523 : ¬ c1 v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))))) := by
                intro h
                obtain ⟨p3439, p3440, p3441, p3442, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn524 : ¬ c2 v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))))) := by
                intro h
                obtain ⟨p3443, p3444, p3445, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn525 : ¬ c3 v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399))))) := by
                intro h
                obtain ⟨p3446, p3447, p3448, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn523 hn524 hn525]
              show v0 = (op p3401 (node v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))))
              have hn526 : ¬ c1 p3401 (node v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))) := by
                intro h
                obtain ⟨p3449, p3450, p3451, p3452, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn527 : ¬ c2 p3401 (node v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))) := by
                intro h
                obtain ⟨p3453, p3454, p3455, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy528 : c3 p3401 (node v0 (node (node p3401 (node p3399 (node p3399 p3399))) (node (node p3401 (node p3399 (node p3399 p3399))) (node p3401 (node p3399 (node p3399 p3399)))))) := c3_intro p3401 v0 p3399
              rw [op_c3 hn526 hn527 hy528]
              show v0 = v0
              rfl
            · by_cases hm529 : c2 p3380 v2
              · obtain ⟨p3459, p3460, p3461, ea529, eb529⟩ := c2_elim hm529
                have e529_0 : (node p3461 (node p3460 (node p3460 p3460))) = v2 := by grind
                subst e529_0
                have e529_1 : (node p3459 p3460) = p3380 := by grind
                subst e529_1
                rw [op_c2 hm516 hm529]
                show v0 = (op p3461 (op v0 (op (node p3461 (node p3460 (node p3460 p3460))) (op (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))))
                have hn530 : ¬ c1 (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))) := by
                  intro h
                  obtain ⟨p3482, p3483, p3484, p3485, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn531 : ¬ c2 (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))) := by
                  intro h
                  obtain ⟨p3486, p3487, p3488, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn532 : ¬ c3 (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))) := by
                  intro h
                  obtain ⟨p3489, p3490, p3491, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn530 hn531 hn532]
                show v0 = (op p3461 (op v0 (op (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))))
                have hn533 : ¬ c1 (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))) := by
                  intro h
                  obtain ⟨p3492, p3493, p3494, p3495, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn534 : ¬ c2 (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))) := by
                  intro h
                  obtain ⟨p3496, p3497, p3498, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn535 : ¬ c3 (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))) := by
                  intro h
                  obtain ⟨p3499, p3500, p3501, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn533 hn534 hn535]
                show v0 = (op p3461 (op v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))))
                have hn536 : ¬ c1 v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))))) := by
                  intro h
                  obtain ⟨p3502, p3503, p3504, p3505, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn537 : ¬ c2 v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))))) := by
                  intro h
                  obtain ⟨p3506, p3507, p3508, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn538 : ¬ c3 v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460))))) := by
                  intro h
                  obtain ⟨p3509, p3510, p3511, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn536 hn537 hn538]
                show v0 = (op p3461 (node v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))))
                have hn539 : ¬ c1 p3461 (node v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))) := by
                  intro h
                  obtain ⟨p3512, p3513, p3514, p3515, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn540 : ¬ c2 p3461 (node v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))) := by
                  intro h
                  obtain ⟨p3516, p3517, p3518, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy541 : c3 p3461 (node v0 (node (node p3461 (node p3460 (node p3460 p3460))) (node (node p3461 (node p3460 (node p3460 p3460))) (node p3461 (node p3460 (node p3460 p3460)))))) := c3_intro p3461 v0 p3460
                rw [op_c3 hn539 hn540 hy541]
                show v0 = v0
                rfl
              · by_cases hm542 : c3 p3380 v2
                · obtain ⟨p3522, p3523, p3524, ea542, eb542⟩ := c3_elim hm542
                  have e542_0 : (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) = v2 := by grind
                  subst e542_0
                  have e542_1 : p3380 = p3522 := by grind
                  subst e542_1
                  rw [op_c3 hm516 hm529 hm542]
                  show v0 = (op p3523 (op v0 (op (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (op (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))))
                  have hn543 : ¬ c1 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) := by
                    intro h
                    obtain ⟨p3548, p3549, p3550, p3551, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn544 : ¬ c2 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) := by
                    intro h
                    obtain ⟨p3552, p3553, p3554, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn545 : ¬ c3 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) := by
                    intro h
                    obtain ⟨p3555, p3556, p3557, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn543 hn544 hn545]
                  show v0 = (op p3523 (op v0 (op (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))))
                  have hn546 : ¬ c1 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))) := by
                    intro h
                    obtain ⟨p3558, p3559, p3560, p3561, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn547 : ¬ c2 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))) := by
                    intro h
                    obtain ⟨p3562, p3563, p3564, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn548 : ¬ c3 (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))) := by
                    intro h
                    obtain ⟨p3565, p3566, p3567, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn546 hn547 hn548]
                  show v0 = (op p3523 (op v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))))
                  have hn549 : ¬ c1 v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))))) := by
                    intro h
                    obtain ⟨p3568, p3569, p3570, p3571, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn550 : ¬ c2 v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))))) := by
                    intro h
                    obtain ⟨p3572, p3573, p3574, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn551 : ¬ c3 v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))))) := by
                    intro h
                    obtain ⟨p3575, p3576, p3577, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn549 hn550 hn551]
                  show v0 = (op p3523 (node v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))))
                  have hn552 : ¬ c1 p3523 (node v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))) := by
                    intro h
                    obtain ⟨p3578, p3579, p3580, p3581, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn553 : ¬ c2 p3523 (node v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))) := by
                    intro h
                    obtain ⟨p3582, p3583, p3584, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy554 : c3 p3523 (node v0 (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524)))))) (node p3523 (node (node p3380 (node p3524 (node p3524 p3524))) (node (node p3380 (node p3524 (node p3524 p3524))) (node p3380 (node p3524 (node p3524 p3524))))))))) := c3_intro p3523 v0 (node p3380 (node p3524 (node p3524 p3524)))
                  rw [op_c3 hn552 hn553 hy554]
                  show v0 = v0
                  rfl
                · rw [op_free hm516 hm529 hm542]
                  show v0 = (op (node p3380 v2) (op v0 (op v2 (op v2 v2))))
                  have hn555 : ¬ c1 v2 v2 := by
                    intro h
                    obtain ⟨p3588, p3589, p3590, p3591, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn556 : ¬ c2 v2 v2 := by
                    intro h
                    obtain ⟨p3592, p3593, p3594, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn557 : ¬ c3 v2 v2 := by
                    intro h
                    obtain ⟨p3595, p3596, p3597, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn555 hn556 hn557]
                  show v0 = (op (node p3380 v2) (op v0 (op v2 (node v2 v2))))
                  have hn558 : ¬ c1 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p3598, p3599, p3600, p3601, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn559 : ¬ c2 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p3602, p3603, p3604, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn560 : ¬ c3 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p3605, p3606, p3607, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn558 hn559 hn560]
                  show v0 = (op (node p3380 v2) (op v0 (node v2 (node v2 v2))))
                  have hn561 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p3608, p3609, p3610, p3611, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn562 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p3612, p3613, p3614, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn563 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p3615, p3616, p3617, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn561 hn562 hn563]
                  show v0 = (op (node p3380 v2) (node v0 (node v2 (node v2 v2))))
                  by_cases hm564 : c1 (node p3380 v2) (node v0 (node v2 (node v2 v2)))
                  · obtain ⟨p3618, p3619, p3620, p3621, ea564, eb564⟩ := c1_elim hm564
                    have e564_0 : (node (node (node p3618 p3618) v2) p3620) = p3380 := by grind
                    subst e564_0
                    have e564_1 : v2 = p3619 := by grind
                    subst e564_1
                    have e564_2 : v0 = p3621 := by grind
                    subst e564_2
                    rw [op_c1 hm564]
                    show v0 = v0
                    rfl
                  · have hy565 : c2 (node p3380 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p3380 v2 v0
                    rw [op_c2 hm564 hy565]
                    show v0 = v0
                    rfl
          · rw [op_free hm413 hm464 hm515]
            show v0 = (op (op (node (node (node v1 v1) v2) v3) v2) (op v0 (op v2 (op v2 v2))))
            have hn566 : ¬ c1 (node (node (node v1 v1) v2) v3) v2 := by
              intro h
              obtain ⟨p3652, p3653, p3654, p3655, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node p3652 p3652) (node p3652 p3652) p3655
              grind [sz]
            by_cases hm567 : c2 (node (node (node v1 v1) v2) v3) v2
            · obtain ⟨p3659, p3660, p3661, ea567, eb567⟩ := c2_elim hm567
              have e567_0 : (node p3661 (node v3 (node v3 v3))) = v2 := by grind
              subst e567_0
              have e567_1 : (node (node v1 v1) (node p3661 (node v3 (node v3 v3)))) = p3659 := by grind
              subst e567_1
              have e567_2 : v3 = p3660 := by grind
              subst e567_2
              rw [op_c2 hn566 hm567]
              show v0 = (op p3661 (op v0 (op (node p3661 (node v3 (node v3 v3))) (op (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))))
              have hn568 : ¬ c1 (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p3681, p3682, p3683, p3684, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn569 : ¬ c2 (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p3685, p3686, p3687, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn570 : ¬ c3 (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p3688, p3689, p3690, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn568 hn569 hn570]
              show v0 = (op p3661 (op v0 (op (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))))
              have hn571 : ¬ c1 (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p3691, p3692, p3693, p3694, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn572 : ¬ c2 (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p3695, p3696, p3697, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn573 : ¬ c3 (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))) := by
                intro h
                obtain ⟨p3698, p3699, p3700, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn571 hn572 hn573]
              show v0 = (op p3661 (op v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))))
              have hn574 : ¬ c1 v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p3701, p3702, p3703, p3704, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn575 : ¬ c2 v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p3705, p3706, p3707, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn576 : ¬ c3 v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3))))) := by
                intro h
                obtain ⟨p3708, p3709, p3710, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn574 hn575 hn576]
              show v0 = (op p3661 (node v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))))
              have hn577 : ¬ c1 p3661 (node v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))) := by
                intro h
                obtain ⟨p3711, p3712, p3713, p3714, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn578 : ¬ c2 p3661 (node v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))) := by
                intro h
                obtain ⟨p3715, p3716, p3717, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy579 : c3 p3661 (node v0 (node (node p3661 (node v3 (node v3 v3))) (node (node p3661 (node v3 (node v3 v3))) (node p3661 (node v3 (node v3 v3)))))) := c3_intro p3661 v0 v3
              rw [op_c3 hn577 hn578 hy579]
              show v0 = v0
              rfl
            · have hn580 : ¬ c3 (node (node (node v1 v1) v2) v3) v2 := by
                intro h
                obtain ⟨p3721, p3722, p3723, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn566 hm567 hn580]
              show v0 = (op (node (node (node (node v1 v1) v2) v3) v2) (op v0 (op v2 (op v2 v2))))
              have hn581 : ¬ c1 v2 v2 := by
                intro h
                obtain ⟨p3724, p3725, p3726, p3727, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn582 : ¬ c2 v2 v2 := by
                intro h
                obtain ⟨p3728, p3729, p3730, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn583 : ¬ c3 v2 v2 := by
                intro h
                obtain ⟨p3731, p3732, p3733, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn581 hn582 hn583]
              show v0 = (op (node (node (node (node v1 v1) v2) v3) v2) (op v0 (op v2 (node v2 v2))))
              have hn584 : ¬ c1 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3734, p3735, p3736, p3737, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn585 : ¬ c2 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3738, p3739, p3740, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn586 : ¬ c3 v2 (node v2 v2) := by
                intro h
                obtain ⟨p3741, p3742, p3743, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn584 hn585 hn586]
              show v0 = (op (node (node (node (node v1 v1) v2) v3) v2) (op v0 (node v2 (node v2 v2))))
              have hn587 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3744, p3745, p3746, p3747, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn588 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3748, p3749, p3750, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn589 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                intro h
                obtain ⟨p3751, p3752, p3753, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn587 hn588 hn589]
              show v0 = (op (node (node (node (node v1 v1) v2) v3) v2) (node v0 (node v2 (node v2 v2))))
              have hy590 : c1 (node (node (node (node v1 v1) v2) v3) v2) (node v0 (node v2 (node v2 v2))) := c1_intro v1 v2 v3 v0
              rw [op_c1 hy590]
              show v0 = v0
              rfl

end MDLab.TermModel.A74726e9163

#print axioms MDLab.TermModel.A74726e9163.law
