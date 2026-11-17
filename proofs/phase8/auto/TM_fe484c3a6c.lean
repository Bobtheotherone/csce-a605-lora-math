/-!
# A term model for  x = (y*(x*x))*((((y*z)*y)*w)*y)  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Afe484c3a6c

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

/-- rule 1:  (node X0 (node X1 X1)) * (node (node (node (node X0 X2) X0) X3) X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l (r a)))) ∧ b = (node (node (node (node (l a) (r (l (l (l b))))) (l a)) (r (l b))) (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 X1)) ∧ b = (node (node (node (node X0 X2) X0) X3) X0) :=
  ⟨(l a), (l (r a)), (r (l (l (l b)))), (r (l b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node X0 (node X1 X1)) (node (node (node (node X0 X2) X0) X3) X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 X0) (node X1 X1)) * (node X0 (node X0 X0))  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (l (r a)) (l (r a)))) ∧ b = (node (l (l a)) (node (l (l a)) (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node X0 X0) (node X1 X1)) ∧ b = (node X0 (node X0 X0)) :=
  ⟨(l (l a)), (l (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node X0 X0) (node X1 X1)) (node X0 (node X0 X0)) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 (node X1 X1)) (node X2 X2)) * (node (node (node X1 (node X0 (node X1 X1))) X3) (node X0 (node X1 X1)))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (l (r a)) (l (r a)))) ∧ b = (node (node (node (l (r (l a))) (node (l (l a)) (node (l (r (l a))) (l (r (l a)))))) (r (l b))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node X1 X1)) (node X2 X2)) ∧ b = (node (node (node X1 (node X0 (node X1 X1))) X3) (node X0 (node X1 X1))) :=
  ⟨(l (l a)), (l (r (l a))), (l (r a)), (r (l b)), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node X0 (node X1 X1)) (node X2 X2)) (node (node (node X1 (node X0 (node X1 X1))) X3) (node X0 (node X1 X1))) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r a)) else if c2 a b then (l (r a)) else if c3 a b then (l (r a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op v1 (op v0 v0)) (op (op (op (op v1 v2) v1) v3) v1)) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op v1 (node v0 v0)) (op (op (op (op v1 v2) v1) v3) v1))
  have hn4 : ¬ c1 v1 (node v0 v0) := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn5 : ¬ c2 v1 (node v0 v0) := by
    intro h
    obtain ⟨p1014, p1015, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c3 v1 (node v0 v0) := by
    intro h
    obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (node v1 (node v0 v0)) (op (op (op (op v1 v2) v1) v3) v1))
  by_cases hm7 : c1 v1 v2
  · obtain ⟨p1020, p1021, p1022, p1023, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node p1020 (node p1021 p1021)) = v1 := by grind
    subst e7_0
    have e7_1 : (node (node (node (node p1020 p1022) p1020) p1023) p1020) = v2 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (node (node p1020 (node p1021 p1021)) (node v0 v0)) (op (op (op p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))))
    have hn8 : ¬ c1 p1021 (node p1020 (node p1021 p1021)) := by
      intro h
      obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c2 p1021 (node p1020 (node p1021 p1021)) := by
      intro h
      obtain ⟨p1032, p1033, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn10 : ¬ c3 p1021 (node p1020 (node p1021 p1021)) := by
      intro h
      obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn8 hn9 hn10]
    show v0 = (op (node (node p1020 (node p1021 p1021)) (node v0 v0)) (op (op (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))))
    by_cases hm11 : c1 (node p1021 (node p1020 (node p1021 p1021))) v3
    · obtain ⟨p1038, p1039, p1040, p1041, ea11, eb11⟩ := c1_elim hm11
      have e11_0 : (node (node (node (node p1021 p1040) p1021) p1041) p1021) = v3 := by grind
      subst e11_0
      have e11_1 : (node p1021 p1021) = p1020 := by grind
      subst e11_1
      have e11_2 : p1021 = p1038 := by grind
      subst e11_2
      have e11_3 : (node p1021 p1021) = p1039 := by grind
      subst e11_3
      rw [op_c1 hm11]
      show v0 = (op (node (node (node p1021 p1021) (node p1021 p1021)) (node v0 v0)) (op (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021))))
      have hn12 : ¬ c1 (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021)) := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn13 : ¬ c2 (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021)) := by
        intro h
        obtain ⟨p1050, p1051, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c3 (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021)) := by
        intro h
        obtain ⟨p1052, p1053, p1054, p1055, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn12 hn13 hn14]
      show v0 = (op (node (node (node p1021 p1021) (node p1021 p1021)) (node v0 v0)) (node (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021))))
      have hn15 : ¬ c1 (node (node (node p1021 p1021) (node p1021 p1021)) (node v0 v0)) (node (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021))) := by
        intro h
        obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy16 : c2 (node (node (node p1021 p1021) (node p1021 p1021)) (node v0 v0)) (node (node p1021 p1021) (node (node p1021 p1021) (node p1021 p1021))) := c2_intro (node p1021 p1021) v0
      rw [op_c2 hn15 hy16]
      show v0 = v0
      rfl
    · by_cases hm17 : c2 (node p1021 (node p1020 (node p1021 p1021))) v3
      · obtain ⟨p1062, p1063, ea17, eb17⟩ := c2_elim hm17
        have e17_0 : (node p1062 (node p1062 p1062)) = v3 := by grind
        subst e17_0
        have e17_1 : (node (node p1062 p1062) (node p1062 p1062)) = p1020 := by grind
        subst e17_1
        have e17_2 : (node p1062 p1062) = p1021 := by grind
        subst e17_2
        have e17_3 : (node (node p1062 p1062) (node p1062 p1062)) = p1063 := by grind
        subst e17_3
        rw [op_c2 hm11 hm17]
        show v0 = (op (node (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) (node v0 v0)) (op (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062)))))
        have hn18 : ¬ c1 (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn19 : ¬ c2 (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) := by
          intro h
          obtain ⟨p1074, p1075, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn20 : ¬ c3 (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) := by
          intro h
          obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn18 hn19 hn20]
        show v0 = (op (node (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) (node v0 v0)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062)))))
        have hn21 : ¬ c1 (node (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) (node v0 v0)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062)))) := by
          intro h
          obtain ⟨p1080, p1081, p1082, p1083, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy22 : c2 (node (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062))) (node v0 v0)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node (node p1062 p1062) (node p1062 p1062)) (node (node p1062 p1062) (node p1062 p1062)))) := c2_intro (node (node p1062 p1062) (node p1062 p1062)) v0
        rw [op_c2 hn21 hy22]
        show v0 = v0
        rfl
      · by_cases hm23 : c3 (node p1021 (node p1020 (node p1021 p1021))) v3
        · obtain ⟨p1086, p1087, p1088, p1089, ea23, eb23⟩ := c3_elim hm23
          have e23_0 : (node (node (node p1087 (node p1086 (node p1087 p1087))) p1089) (node p1086 (node p1087 p1087))) = v3 := by grind
          subst e23_0
          have e23_1 : (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) = p1020 := by grind
          subst e23_1
          have e23_2 : (node p1086 (node p1087 p1087)) = p1021 := by grind
          subst e23_2
          have e23_3 : (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) = p1088 := by grind
          subst e23_3
          rw [op_c3 hm11 hm17 hm23]
          show v0 = (op (node (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) (node v0 v0)) (op (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))))))
          have hn24 : ¬ c1 (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) := by
            intro h
            obtain ⟨p1100, p1101, p1102, p1103, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn25 : ¬ c2 (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) := by
            intro h
            obtain ⟨p1104, p1105, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn26 : ¬ c3 (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) := by
            intro h
            obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn24 hn25 hn26]
          show v0 = (op (node (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) (node v0 v0)) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))))))
          have hn27 : ¬ c1 (node (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) (node v0 v0)) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))))) := by
            intro h
            obtain ⟨p1110, p1111, p1112, p1113, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy28 : c2 (node (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087)))) (node v0 v0)) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))))) := c2_intro (node (node p1086 (node p1087 p1087)) (node p1086 (node p1087 p1087))) v0
          rw [op_c2 hn27 hy28]
          show v0 = v0
          rfl
        · rw [op_free hm11 hm17 hm23]
          show v0 = (op (node (node p1020 (node p1021 p1021)) (node v0 v0)) (op (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))))
          have hn29 : ¬ c1 (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021)) := by
            intro h
            obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn30 : ¬ c2 (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021)) := by
            intro h
            obtain ⟨p1120, p1121, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn31 : ¬ c3 (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021)) := by
            intro h
            obtain ⟨p1122, p1123, p1124, p1125, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn29 hn30 hn31]
          show v0 = (op (node (node p1020 (node p1021 p1021)) (node v0 v0)) (node (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))))
          have hn32 : ¬ c1 (node (node p1020 (node p1021 p1021)) (node v0 v0)) (node (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))) := by
            intro h
            obtain ⟨p1126, p1127, p1128, p1129, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn33 : ¬ c2 (node (node p1020 (node p1021 p1021)) (node v0 v0)) (node (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))) := by
            intro h
            obtain ⟨p1130, p1131, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy34 : c3 (node (node p1020 (node p1021 p1021)) (node v0 v0)) (node (node (node p1021 (node p1020 (node p1021 p1021))) v3) (node p1020 (node p1021 p1021))) := c3_intro p1020 p1021 v0 v3
          rw [op_c3 hn32 hn33 hy34]
          show v0 = v0
          rfl
  · by_cases hm35 : c2 v1 v2
    · obtain ⟨p1136, p1137, ea35, eb35⟩ := c2_elim hm35
      have e35_0 : (node (node p1136 p1136) (node p1137 p1137)) = v1 := by grind
      subst e35_0
      have e35_1 : (node p1136 (node p1136 p1136)) = v2 := by grind
      subst e35_1
      rw [op_c2 hm7 hm35]
      show v0 = (op (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (op (op (op p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))))
      have hn36 : ¬ c1 p1137 (node (node p1136 p1136) (node p1137 p1137)) := by
        intro h
        obtain ⟨p1144, p1145, p1146, p1147, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn37 : ¬ c2 p1137 (node (node p1136 p1136) (node p1137 p1137)) := by
        intro h
        obtain ⟨p1148, p1149, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn38 : ¬ c3 p1137 (node (node p1136 p1136) (node p1137 p1137)) := by
        intro h
        obtain ⟨p1150, p1151, p1152, p1153, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn36 hn37 hn38]
      show v0 = (op (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (op (op (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))))
      by_cases hm39 : c1 (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3
      · obtain ⟨p1154, p1155, p1156, p1157, ea39, eb39⟩ := c1_elim hm39
        have e39_0 : (node (node (node (node p1136 p1156) p1136) p1157) p1136) = v3 := by grind
        subst e39_0
        have e39_1 : p1136 = p1137 := by grind
        subst e39_1
        have e39_2 : p1136 = p1154 := by grind
        subst e39_2
        have e39_3 : (node p1136 p1136) = p1155 := by grind
        subst e39_3
        rw [op_c1 hm39]
        show v0 = (op (node (node (node p1136 p1136) (node p1136 p1136)) (node v0 v0)) (op (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136))))
        have hn40 : ¬ c1 (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136)) := by
          intro h
          obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn41 : ¬ c2 (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136)) := by
          intro h
          obtain ⟨p1170, p1171, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn42 : ¬ c3 (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136)) := by
          intro h
          obtain ⟨p1172, p1173, p1174, p1175, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn40 hn41 hn42]
        show v0 = (op (node (node (node p1136 p1136) (node p1136 p1136)) (node v0 v0)) (node (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136))))
        have hn43 : ¬ c1 (node (node (node p1136 p1136) (node p1136 p1136)) (node v0 v0)) (node (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136))) := by
          intro h
          obtain ⟨p1176, p1177, p1178, p1179, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy44 : c2 (node (node (node p1136 p1136) (node p1136 p1136)) (node v0 v0)) (node (node p1136 p1136) (node (node p1136 p1136) (node p1136 p1136))) := c2_intro (node p1136 p1136) v0
        rw [op_c2 hn43 hy44]
        show v0 = v0
        rfl
      · by_cases hm45 : c2 (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3
        · obtain ⟨p1182, p1183, ea45, eb45⟩ := c2_elim hm45
          have e45_0 : (node p1182 (node p1182 p1182)) = v3 := by grind
          subst e45_0
          have e45_1 : (node p1182 p1182) = p1136 := by grind
          subst e45_1
          have e45_2 : (node p1182 p1182) = p1137 := by grind
          subst e45_2
          have e45_3 : (node (node p1182 p1182) (node p1182 p1182)) = p1183 := by grind
          subst e45_3
          rw [op_c2 hm39 hm45]
          show v0 = (op (node (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) (node v0 v0)) (op (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182)))))
          have hn46 : ¬ c1 (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) := by
            intro h
            obtain ⟨p1194, p1195, p1196, p1197, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn47 : ¬ c2 (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) := by
            intro h
            obtain ⟨p1198, p1199, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn48 : ¬ c3 (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) := by
            intro h
            obtain ⟨p1200, p1201, p1202, p1203, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn46 hn47 hn48]
          show v0 = (op (node (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) (node v0 v0)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182)))))
          have hn49 : ¬ c1 (node (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) (node v0 v0)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182)))) := by
            intro h
            obtain ⟨p1204, p1205, p1206, p1207, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy50 : c2 (node (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182))) (node v0 v0)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node (node p1182 p1182) (node p1182 p1182)) (node (node p1182 p1182) (node p1182 p1182)))) := c2_intro (node (node p1182 p1182) (node p1182 p1182)) v0
          rw [op_c2 hn49 hy50]
          show v0 = v0
          rfl
        · by_cases hm51 : c3 (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3
          · obtain ⟨p1210, p1211, p1212, p1213, ea51, eb51⟩ := c3_elim hm51
            have e51_0 : (node (node (node p1211 (node p1210 (node p1211 p1211))) p1213) (node p1210 (node p1211 p1211))) = v3 := by grind
            subst e51_0
            have e51_1 : (node p1210 (node p1211 p1211)) = p1136 := by grind
            subst e51_1
            have e51_2 : (node p1210 (node p1211 p1211)) = p1137 := by grind
            subst e51_2
            have e51_3 : (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) = p1212 := by grind
            subst e51_3
            rw [op_c3 hm39 hm45 hm51]
            show v0 = (op (node (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) (node v0 v0)) (op (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))))))
            have hn52 : ¬ c1 (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) := by
              intro h
              obtain ⟨p1228, p1229, p1230, p1231, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn53 : ¬ c2 (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) := by
              intro h
              obtain ⟨p1232, p1233, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn54 : ¬ c3 (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) := by
              intro h
              obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn52 hn53 hn54]
            show v0 = (op (node (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) (node v0 v0)) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))))))
            have hn55 : ¬ c1 (node (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) (node v0 v0)) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))))) := by
              intro h
              obtain ⟨p1238, p1239, p1240, p1241, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy56 : c2 (node (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211)))) (node v0 v0)) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))))) := c2_intro (node (node p1210 (node p1211 p1211)) (node p1210 (node p1211 p1211))) v0
            rw [op_c2 hn55 hy56]
            show v0 = v0
            rfl
          · rw [op_free hm39 hm45 hm51]
            show v0 = (op (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (op (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))))
            have hn57 : ¬ c1 (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137)) := by
              intro h
              obtain ⟨p1244, p1245, p1246, p1247, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn58 : ¬ c2 (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137)) := by
              intro h
              obtain ⟨p1248, p1249, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn59 : ¬ c3 (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137)) := by
              intro h
              obtain ⟨p1250, p1251, p1252, p1253, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn57 hn58 hn59]
            show v0 = (op (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (node (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))))
            have hn60 : ¬ c1 (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (node (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))) := by
              intro h
              obtain ⟨p1254, p1255, p1256, p1257, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn61 : ¬ c2 (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (node (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))) := by
              intro h
              obtain ⟨p1258, p1259, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy62 : c3 (node (node (node p1136 p1136) (node p1137 p1137)) (node v0 v0)) (node (node (node p1137 (node (node p1136 p1136) (node p1137 p1137))) v3) (node (node p1136 p1136) (node p1137 p1137))) := c3_intro (node p1136 p1136) p1137 v0 v3
            rw [op_c3 hn60 hn61 hy62]
            show v0 = v0
            rfl
    · by_cases hm63 : c3 v1 v2
      · obtain ⟨p1264, p1265, p1266, p1267, ea63, eb63⟩ := c3_elim hm63
        have e63_0 : (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) = v1 := by grind
        subst e63_0
        have e63_1 : (node (node (node p1265 (node p1264 (node p1265 p1265))) p1267) (node p1264 (node p1265 p1265))) = v2 := by grind
        subst e63_1
        rw [op_c3 hm7 hm35 hm63]
        show v0 = (op (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (op (op (op p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))))
        have hn64 : ¬ c1 p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
          intro h
          obtain ⟨p1278, p1279, p1280, p1281, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn65 : ¬ c2 p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
          intro h
          obtain ⟨p1282, p1283, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn66 : ¬ c3 p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
          intro h
          obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn64 hn65 hn66]
        show v0 = (op (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (op (op (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))))
        by_cases hm67 : c1 (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3
        · obtain ⟨p1288, p1289, p1290, p1291, ea67, eb67⟩ := c1_elim hm67
          have e67_0 : (node (node (node (node (node p1265 p1265) p1290) (node p1265 p1265)) p1291) (node p1265 p1265)) = v3 := by grind
          subst e67_0
          have e67_1 : (node p1265 p1265) = p1264 := by grind
          subst e67_1
          have e67_2 : (node p1265 p1265) = p1266 := by grind
          subst e67_2
          have e67_3 : (node p1265 p1265) = p1288 := by grind
          subst e67_3
          have e67_4 : (node (node p1265 p1265) (node p1265 p1265)) = p1289 := by grind
          subst e67_4
          rw [op_c1 hm67]
          show v0 = (op (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (op (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))))
          have hn68 : ¬ c1 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
            intro h
            obtain ⟨p1302, p1303, p1304, p1305, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn69 : ¬ c2 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
            intro h
            obtain ⟨p1306, p1307, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn70 : ¬ c3 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
            intro h
            obtain ⟨p1308, p1309, p1310, p1311, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn68 hn69 hn70]
          show v0 = (op (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))))
          have hn71 : ¬ c1 (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))) := by
            intro h
            obtain ⟨p1312, p1313, p1314, p1315, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy72 : c2 (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))) := c2_intro (node (node p1265 p1265) (node p1265 p1265)) v0
          rw [op_c2 hn71 hy72]
          show v0 = v0
          rfl
        · by_cases hm73 : c2 (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3
          · obtain ⟨p1318, p1319, ea73, eb73⟩ := c2_elim hm73
            have e73_0 : (node p1265 (node p1265 p1265)) = v3 := by grind
            subst e73_0
            have e73_1 : (node p1265 p1265) = p1264 := by grind
            subst e73_1
            have e73_2 : (node p1265 p1265) = p1266 := by grind
            subst e73_2
            have e73_3 : p1265 = p1318 := by grind
            subst e73_3
            have e73_4 : (node (node p1265 p1265) (node p1265 p1265)) = p1319 := by grind
            subst e73_4
            rw [op_c2 hm67 hm73]
            show v0 = (op (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (op (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))))
            have hn74 : ¬ c1 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
              intro h
              obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn75 : ¬ c2 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
              intro h
              obtain ⟨p1336, p1337, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn76 : ¬ c3 (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn74 hn75 hn76]
            show v0 = (op (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))))
            have hn77 : ¬ c1 (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))) := by
              intro h
              obtain ⟨p1342, p1343, p1344, p1345, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy78 : c2 (node (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265))) (node v0 v0)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node (node p1265 p1265) (node p1265 p1265)) (node (node p1265 p1265) (node p1265 p1265)))) := c2_intro (node (node p1265 p1265) (node p1265 p1265)) v0
            rw [op_c2 hn77 hy78]
            show v0 = v0
            rfl
          · by_cases hm79 : c3 (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3
            · obtain ⟨p1348, p1349, p1350, p1351, ea79, eb79⟩ := c3_elim hm79
              have e79_0 : (node (node (node p1349 (node (node p1349 p1349) (node p1349 p1349))) p1351) (node (node p1349 p1349) (node p1349 p1349))) = v3 := by grind
              subst e79_0
              have e79_1 : (node (node p1349 p1349) (node p1349 p1349)) = p1264 := by grind
              subst e79_1
              have e79_2 : (node p1349 p1349) = p1265 := by grind
              subst e79_2
              have e79_3 : (node (node p1349 p1349) (node p1349 p1349)) = p1266 := by grind
              subst e79_3
              have e79_4 : (node p1349 p1349) = p1348 := by grind
              subst e79_4
              have e79_5 : (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) = p1350 := by grind
              subst e79_5
              rw [op_c3 hm67 hm73 hm79]
              show v0 = (op (node (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) (node v0 v0)) (op (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))))))
              have hn80 : ¬ c1 (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) := by
                intro h
                obtain ⟨p1368, p1369, p1370, p1371, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn81 : ¬ c2 (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) := by
                intro h
                obtain ⟨p1372, p1373, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn82 : ¬ c3 (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) := by
                intro h
                obtain ⟨p1374, p1375, p1376, p1377, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn80 hn81 hn82]
              show v0 = (op (node (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) (node v0 v0)) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))))))
              have hn83 : ¬ c1 (node (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) (node v0 v0)) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))))) := by
                intro h
                obtain ⟨p1378, p1379, p1380, p1381, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy84 : c2 (node (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349)))) (node v0 v0)) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))))) := c2_intro (node (node (node p1349 p1349) (node p1349 p1349)) (node (node p1349 p1349) (node p1349 p1349))) v0
              rw [op_c2 hn83 hy84]
              show v0 = v0
              rfl
            · rw [op_free hm67 hm73 hm79]
              show v0 = (op (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (op (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))))
              have hn85 : ¬ c1 (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
                intro h
                obtain ⟨p1384, p1385, p1386, p1387, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn86 : ¬ c2 (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
                intro h
                obtain ⟨p1388, p1389, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn87 : ¬ c3 (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) := by
                intro h
                obtain ⟨p1390, p1391, p1392, p1393, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn85 hn86 hn87]
              show v0 = (op (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (node (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))))
              have hn88 : ¬ c1 (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (node (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) := by
                intro h
                obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn89 : ¬ c2 (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (node (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) := by
                intro h
                obtain ⟨p1398, p1399, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy90 : c3 (node (node (node p1264 (node p1265 p1265)) (node p1266 p1266)) (node v0 v0)) (node (node (node p1266 (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) v3) (node (node p1264 (node p1265 p1265)) (node p1266 p1266))) := c3_intro (node p1264 (node p1265 p1265)) p1266 v0 v3
              rw [op_c3 hn88 hn89 hy90]
              show v0 = v0
              rfl
      · rw [op_free hm7 hm35 hm63]
        show v0 = (op (node v1 (node v0 v0)) (op (op (op (node v1 v2) v1) v3) v1))
        have hn91 : ¬ c1 (node v1 v2) v1 := by
          intro h
          obtain ⟨p1404, p1405, p1406, p1407, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn92 : ¬ c2 (node v1 v2) v1 := by
          intro h
          obtain ⟨p1408, p1409, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn93 : ¬ c3 (node v1 v2) v1 := by
          intro h
          obtain ⟨p1410, p1411, p1412, p1413, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn91 hn92 hn93]
        show v0 = (op (node v1 (node v0 v0)) (op (op (node (node v1 v2) v1) v3) v1))
        by_cases hm94 : c1 (node (node v1 v2) v1) v3
        · obtain ⟨p1414, p1415, p1416, p1417, ea94, eb94⟩ := c1_elim hm94
          have e94_0 : (node p1415 p1415) = v1 := by grind
          subst e94_0
          have e94_1 : (node (node (node (node (node (node p1415 p1415) v2) p1416) (node (node p1415 p1415) v2)) p1417) (node (node p1415 p1415) v2)) = v3 := by grind
          subst e94_1
          have e94_2 : (node (node p1415 p1415) v2) = p1414 := by grind
          subst e94_2
          rw [op_c1 hm94]
          show v0 = (op (node (node p1415 p1415) (node v0 v0)) (op p1415 (node p1415 p1415)))
          have hn95 : ¬ c1 p1415 (node p1415 p1415) := by
            intro h
            obtain ⟨p1432, p1433, p1434, p1435, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn96 : ¬ c2 p1415 (node p1415 p1415) := by
            intro h
            obtain ⟨p1436, p1437, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn97 : ¬ c3 p1415 (node p1415 p1415) := by
            intro h
            obtain ⟨p1438, p1439, p1440, p1441, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn95 hn96 hn97]
          show v0 = (op (node (node p1415 p1415) (node v0 v0)) (node p1415 (node p1415 p1415)))
          have hn98 : ¬ c1 (node (node p1415 p1415) (node v0 v0)) (node p1415 (node p1415 p1415)) := by
            intro h
            obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy99 : c2 (node (node p1415 p1415) (node v0 v0)) (node p1415 (node p1415 p1415)) := c2_intro p1415 v0
          rw [op_c2 hn98 hy99]
          show v0 = v0
          rfl
        · by_cases hm100 : c2 (node (node v1 v2) v1) v3
          · obtain ⟨p1448, p1449, ea100, eb100⟩ := c2_elim hm100
            have e100_0 : (node p1449 p1449) = v1 := by grind
            subst e100_0
            have e100_1 : (node p1449 p1449) = v2 := by grind
            subst e100_1
            have e100_2 : (node (node p1449 p1449) (node (node p1449 p1449) (node p1449 p1449))) = v3 := by grind
            subst e100_2
            have e100_3 : (node p1449 p1449) = p1448 := by grind
            subst e100_3
            rw [op_c2 hm94 hm100]
            show v0 = (op (node (node p1449 p1449) (node v0 v0)) (op p1449 (node p1449 p1449)))
            have hn101 : ¬ c1 p1449 (node p1449 p1449) := by
              intro h
              obtain ⟨p1466, p1467, p1468, p1469, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn102 : ¬ c2 p1449 (node p1449 p1449) := by
              intro h
              obtain ⟨p1470, p1471, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn103 : ¬ c3 p1449 (node p1449 p1449) := by
              intro h
              obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn101 hn102 hn103]
            show v0 = (op (node (node p1449 p1449) (node v0 v0)) (node p1449 (node p1449 p1449)))
            have hn104 : ¬ c1 (node (node p1449 p1449) (node v0 v0)) (node p1449 (node p1449 p1449)) := by
              intro h
              obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy105 : c2 (node (node p1449 p1449) (node v0 v0)) (node p1449 (node p1449 p1449)) := c2_intro p1449 v0
            rw [op_c2 hn104 hy105]
            show v0 = v0
            rfl
          · by_cases hm106 : c3 (node (node v1 v2) v1) v3
            · obtain ⟨p1482, p1483, p1484, p1485, ea106, eb106⟩ := c3_elim hm106
              have e106_0 : (node p1484 p1484) = v1 := by grind
              subst e106_0
              have e106_1 : (node p1483 p1483) = v2 := by grind
              subst e106_1
              have e106_2 : (node (node (node p1483 (node (node p1484 p1484) (node p1483 p1483))) p1485) (node (node p1484 p1484) (node p1483 p1483))) = v3 := by grind
              subst e106_2
              have e106_3 : (node p1484 p1484) = p1482 := by grind
              subst e106_3
              rw [op_c3 hm94 hm100 hm106]
              show v0 = (op (node (node p1484 p1484) (node v0 v0)) (op p1484 (node p1484 p1484)))
              have hn107 : ¬ c1 p1484 (node p1484 p1484) := by
                intro h
                obtain ⟨p1506, p1507, p1508, p1509, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn108 : ¬ c2 p1484 (node p1484 p1484) := by
                intro h
                obtain ⟨p1510, p1511, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn109 : ¬ c3 p1484 (node p1484 p1484) := by
                intro h
                obtain ⟨p1512, p1513, p1514, p1515, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn107 hn108 hn109]
              show v0 = (op (node (node p1484 p1484) (node v0 v0)) (node p1484 (node p1484 p1484)))
              have hn110 : ¬ c1 (node (node p1484 p1484) (node v0 v0)) (node p1484 (node p1484 p1484)) := by
                intro h
                obtain ⟨p1516, p1517, p1518, p1519, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy111 : c2 (node (node p1484 p1484) (node v0 v0)) (node p1484 (node p1484 p1484)) := c2_intro p1484 v0
              rw [op_c2 hn110 hy111]
              show v0 = v0
              rfl
            · rw [op_free hm94 hm100 hm106]
              show v0 = (op (node v1 (node v0 v0)) (op (node (node (node v1 v2) v1) v3) v1))
              have hn112 : ¬ c1 (node (node (node v1 v2) v1) v3) v1 := by
                intro h
                obtain ⟨p1522, p1523, p1524, p1525, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn113 : ¬ c2 (node (node (node v1 v2) v1) v3) v1 := by
                intro h
                obtain ⟨p1526, p1527, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn114 : ¬ c3 (node (node (node v1 v2) v1) v3) v1 := by
                intro h
                obtain ⟨p1528, p1529, p1530, p1531, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn112 hn113 hn114]
              show v0 = (op (node v1 (node v0 v0)) (node (node (node (node v1 v2) v1) v3) v1))
              have hy115 : c1 (node v1 (node v0 v0)) (node (node (node (node v1 v2) v1) v3) v1) := c1_intro v1 v0 v2 v3
              rw [op_c1 hy115]
              show v0 = v0
              rfl

end MDLab.TermModel.Afe484c3a6c

#print axioms MDLab.TermModel.Afe484c3a6c.law
