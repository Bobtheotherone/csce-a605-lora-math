/-!
# A term model for  x = (((y*y)*x)*((y*y)*(x*(z*x))))*y  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aaa0fd6046a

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

/-- rule 1:  (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (node (l (l (l a))) (l (l (l a)))) (node (r (l a)) (node (l (r (r (r a)))) (r (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (l (r (r (r a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (node (l (l (l a))) (l (l (l a)))) (node (r (l a)) (r (r (r a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (r (r (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) * X0  ->  (node (node (node X1 X1) X2) (node (node X1 X1) X3)) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a))))))) (node (node (l (l (l a))) (l (l (l a)))) (r (l (r (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r (r (r (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (r (l a)) else if c3 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a)))))) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v0) (op (op v1 v1) (op v0 (op v2 v0)))) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (node v1 v1) v0) (op (node v1 v1) (op v0 (op v2 v0)))) v1)
  have hn4 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1013, p1014, p1015, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (op v2 v0)))) v1)
  by_cases hm7 : c1 v2 v0
  · obtain ⟨p1020, p1021, p1022, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node v0 v0) p1021) (node (node v0 v0) (node p1021 (node p1022 p1021)))) = v2 := by grind
    subst e7_0
    have e7_1 : v0 = p1020 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 p1021))) v1)
    by_cases hm8 : c1 v0 p1021
    · obtain ⟨p1026, p1027, p1028, ea8, eb8⟩ := c1_elim hm8
      have e8_0 : (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027)))) = v0 := by grind
      subst e8_0
      have e8_1 : p1021 = p1026 := by grind
      subst e8_1
      rw [op_c1 hm8]
      show (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027)))) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (op (node v1 v1) p1027)) v1)
      have hn9 : ¬ c1 (node v1 v1) p1027 := by
        intro h
        obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c2 (node v1 v1) p1027 := by
        intro h
        obtain ⟨p1035, p1036, p1037, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c3 (node v1 v1) p1027 := by
        intro h
        obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn9 hn10 hn11]
      show (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027)))) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027)) v1)
      have hn12 : ¬ c1 (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c2 (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c3 (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027) := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn12 hn13 hn14]
      show (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027)))) = (op (node (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027)) v1)
      have hn15 : ¬ c1 (node (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027)) v1 := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027)) v1 := by
        intro h
        obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy17 : c3 (node (node (node v1 v1) (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))) (node (node v1 v1) p1027)) v1 := c3_intro v1 p1021 p1027 (node p1027 (node p1028 p1027))
      rw [op_c3 hn15 hn16 hy17]
      show (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027)))) = (node (node (node p1021 p1021) p1027) (node (node p1021 p1021) (node p1027 (node p1028 p1027))))
      rfl
    · by_cases hm18 : c2 v0 p1021
      · obtain ⟨p1062, p1063, p1064, ea18, eb18⟩ := c2_elim hm18
        have e18_0 : (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064))) = v0 := by grind
        subst e18_0
        have e18_1 : p1021 = p1062 := by grind
        subst e18_1
        rw [op_c2 hm8 hm18]
        show (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064))) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (op (node v1 v1) p1063)) v1)
        have hn19 : ¬ c1 (node v1 v1) p1063 := by
          intro h
          obtain ⟨p1071, p1072, p1073, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn20 : ¬ c2 (node v1 v1) p1063 := by
          intro h
          obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c3 (node v1 v1) p1063 := by
          intro h
          obtain ⟨p1077, p1078, p1079, p1080, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn19 hn20 hn21]
        show (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064))) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063)) v1)
        have hn22 : ¬ c1 (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063) := by
          intro h
          obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063) := by
          intro h
          obtain ⟨p1084, p1085, p1086, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c3 (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063) := by
          intro h
          obtain ⟨p1087, p1088, p1089, p1090, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23 hn24]
        show (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064))) = (op (node (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063)) v1)
        have hn25 : ¬ c1 (node (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063)) v1 := by
          intro h
          obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c2 (node (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063)) v1 := by
          intro h
          obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy27 : c3 (node (node (node v1 v1) (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))) (node (node v1 v1) p1063)) v1 := c3_intro v1 p1021 p1063 (node p1063 p1064)
        rw [op_c3 hn25 hn26 hy27]
        show (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064))) = (node (node (node p1021 p1021) p1063) (node (node p1021 p1021) (node p1063 p1064)))
        rfl
      · by_cases hm28 : c3 v0 p1021
        · obtain ⟨p1101, p1102, p1103, p1104, ea28, eb28⟩ := c3_elim hm28
          have e28_0 : (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103)) = v0 := by grind
          subst e28_0
          have e28_1 : p1021 = p1101 := by grind
          subst e28_1
          rw [op_c3 hm8 hm18 hm28]
          show (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103)) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (op (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1)
          have hn29 : ¬ c1 (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)) := by
            intro h
            obtain ⟨p1115, p1116, p1117, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)) := by
            intro h
            obtain ⟨p1118, p1119, p1120, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c3 (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)) := by
            intro h
            obtain ⟨p1121, p1122, p1123, p1124, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn29 hn30 hn31]
          show (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103)) = (op (op (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1)
          have hn32 : ¬ c1 (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) := by
            intro h
            obtain ⟨p1125, p1126, p1127, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn33 : ¬ c2 (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) := by
            intro h
            obtain ⟨p1128, p1129, p1130, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn34 : ¬ c3 (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) := by
            intro h
            obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn32 hn33 hn34]
          show (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103)) = (op (node (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1)
          have hn35 : ¬ c1 (node (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1 := by
            intro h
            obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c2 (node (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1 := by
            intro h
            obtain ⟨p1138, p1139, p1140, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy37 : c3 (node (node (node v1 v1) (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))) (node (node v1 v1) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)))) v1 := c3_intro v1 p1021 (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104)) p1103
          rw [op_c3 hn35 hn36 hy37]
          show (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103)) = (node (node (node p1021 p1021) (node (node (node p1102 p1102) p1103) (node (node p1102 p1102) p1104))) (node (node p1021 p1021) p1103))
          rfl
        · rw [op_free hm8 hm18 hm28]
          show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 p1021))) v1)
          have hn38 : ¬ c1 (node v1 v1) (node v0 p1021) := by
            intro h
            obtain ⟨p1145, p1146, p1147, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c2 (node v1 v1) (node v0 p1021) := by
            intro h
            obtain ⟨p1148, p1149, p1150, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn40 : ¬ c3 (node v1 v1) (node v0 p1021) := by
            intro h
            obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn38 hn39 hn40]
          show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021))) v1)
          have hn41 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021)) := by
            intro h
            obtain ⟨p1155, p1156, p1157, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021)) := by
            intro h
            obtain ⟨p1158, p1159, p1160, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c3 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021)) := by
            intro h
            obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn41 hn42 hn43]
          show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021))) v1)
          by_cases hm44 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021))) v1
          · obtain ⟨p1165, p1166, p1167, ea44, eb44⟩ := c1_elim hm44
            have e44_0 : (node p1167 v0) = p1021 := by grind
            subst e44_0
            have e44_1 : v1 = p1165 := by grind
            subst e44_1
            have e44_2 : v0 = p1166 := by grind
            subst e44_2
            rw [op_c1 hm44]
            show v0 = v0
            rfl
          · have hy45 : c2 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1021))) v1 := c2_intro v1 v0 p1021
            rw [op_c2 hm44 hy45]
            show v0 = v0
            rfl
  · by_cases hm46 : c2 v2 v0
    · obtain ⟨p1184, p1185, p1186, ea46, eb46⟩ := c2_elim hm46
      have e46_0 : (node (node (node v0 v0) p1185) (node (node v0 v0) (node p1185 p1186))) = v2 := by grind
      subst e46_0
      have e46_1 : v0 = p1184 := by grind
      subst e46_1
      rw [op_c2 hm7 hm46]
      show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 p1185))) v1)
      by_cases hm47 : c1 v0 p1185
      · obtain ⟨p1193, p1194, p1195, ea47, eb47⟩ := c1_elim hm47
        have e47_0 : (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194)))) = v0 := by grind
        subst e47_0
        have e47_1 : p1185 = p1193 := by grind
        subst e47_1
        rw [op_c1 hm47]
        show (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194)))) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (op (node v1 v1) p1194)) v1)
        have hn48 : ¬ c1 (node v1 v1) p1194 := by
          intro h
          obtain ⟨p1202, p1203, p1204, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c2 (node v1 v1) p1194 := by
          intro h
          obtain ⟨p1205, p1206, p1207, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c3 (node v1 v1) p1194 := by
          intro h
          obtain ⟨p1208, p1209, p1210, p1211, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn48 hn49 hn50]
        show (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194)))) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194)) v1)
        have hn51 : ¬ c1 (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194) := by
          intro h
          obtain ⟨p1212, p1213, p1214, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c2 (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194) := by
          intro h
          obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c3 (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194) := by
          intro h
          obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn51 hn52 hn53]
        show (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194)))) = (op (node (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194)) v1)
        have hn54 : ¬ c1 (node (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194)) v1 := by
          intro h
          obtain ⟨p1222, p1223, p1224, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c2 (node (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194)) v1 := by
          intro h
          obtain ⟨p1225, p1226, p1227, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy56 : c3 (node (node (node v1 v1) (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))) (node (node v1 v1) p1194)) v1 := c3_intro v1 p1185 p1194 (node p1194 (node p1195 p1194))
        rw [op_c3 hn54 hn55 hy56]
        show (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194)))) = (node (node (node p1185 p1185) p1194) (node (node p1185 p1185) (node p1194 (node p1195 p1194))))
        rfl
      · by_cases hm57 : c2 v0 p1185
        · obtain ⟨p1232, p1233, p1234, ea57, eb57⟩ := c2_elim hm57
          have e57_0 : (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234))) = v0 := by grind
          subst e57_0
          have e57_1 : p1185 = p1232 := by grind
          subst e57_1
          rw [op_c2 hm47 hm57]
          show (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234))) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (op (node v1 v1) p1233)) v1)
          have hn58 : ¬ c1 (node v1 v1) p1233 := by
            intro h
            obtain ⟨p1244, p1245, p1246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c2 (node v1 v1) p1233 := by
            intro h
            obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn60 : ¬ c3 (node v1 v1) p1233 := by
            intro h
            obtain ⟨p1250, p1251, p1252, p1253, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn58 hn59 hn60]
          show (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234))) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233)) v1)
          have hn61 : ¬ c1 (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233) := by
            intro h
            obtain ⟨p1254, p1255, p1256, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233) := by
            intro h
            obtain ⟨p1257, p1258, p1259, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233) := by
            intro h
            obtain ⟨p1260, p1261, p1262, p1263, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63]
          show (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234))) = (op (node (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233)) v1)
          have hn64 : ¬ c1 (node (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233)) v1 := by
            intro h
            obtain ⟨p1264, p1265, p1266, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn65 : ¬ c2 (node (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233)) v1 := by
            intro h
            obtain ⟨p1267, p1268, p1269, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy66 : c3 (node (node (node v1 v1) (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))) (node (node v1 v1) p1233)) v1 := c3_intro v1 p1185 p1233 (node p1233 p1234)
          rw [op_c3 hn64 hn65 hy66]
          show (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234))) = (node (node (node p1185 p1185) p1233) (node (node p1185 p1185) (node p1233 p1234)))
          rfl
        · by_cases hm67 : c3 v0 p1185
          · obtain ⟨p1274, p1275, p1276, p1277, ea67, eb67⟩ := c3_elim hm67
            have e67_0 : (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276)) = v0 := by grind
            subst e67_0
            have e67_1 : p1185 = p1274 := by grind
            subst e67_1
            rw [op_c3 hm47 hm57 hm67]
            show (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276)) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (op (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1)
            have hn68 : ¬ c1 (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)) := by
              intro h
              obtain ⟨p1291, p1292, p1293, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c2 (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)) := by
              intro h
              obtain ⟨p1294, p1295, p1296, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn70 : ¬ c3 (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)) := by
              intro h
              obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn68 hn69 hn70]
            show (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276)) = (op (op (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1)
            have hn71 : ¬ c1 (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) := by
              intro h
              obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c2 (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) := by
              intro h
              obtain ⟨p1304, p1305, p1306, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn73 : ¬ c3 (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) := by
              intro h
              obtain ⟨p1307, p1308, p1309, p1310, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn71 hn72 hn73]
            show (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276)) = (op (node (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1)
            have hn74 : ¬ c1 (node (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1 := by
              intro h
              obtain ⟨p1311, p1312, p1313, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c2 (node (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1 := by
              intro h
              obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy76 : c3 (node (node (node v1 v1) (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))) (node (node v1 v1) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)))) v1 := c3_intro v1 p1185 (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277)) p1276
            rw [op_c3 hn74 hn75 hy76]
            show (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276)) = (node (node (node p1185 p1185) (node (node (node p1275 p1275) p1276) (node (node p1275 p1275) p1277))) (node (node p1185 p1185) p1276))
            rfl
          · rw [op_free hm47 hm57 hm67]
            show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 p1185))) v1)
            have hn77 : ¬ c1 (node v1 v1) (node v0 p1185) := by
              intro h
              obtain ⟨p1321, p1322, p1323, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c2 (node v1 v1) (node v0 p1185) := by
              intro h
              obtain ⟨p1324, p1325, p1326, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c3 (node v1 v1) (node v0 p1185) := by
              intro h
              obtain ⟨p1327, p1328, p1329, p1330, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn77 hn78 hn79]
            show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185))) v1)
            have hn80 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185)) := by
              intro h
              obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185)) := by
              intro h
              obtain ⟨p1334, p1335, p1336, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c3 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185)) := by
              intro h
              obtain ⟨p1337, p1338, p1339, p1340, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn80 hn81 hn82]
            show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185))) v1)
            by_cases hm83 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185))) v1
            · obtain ⟨p1341, p1342, p1343, ea83, eb83⟩ := c1_elim hm83
              have e83_0 : (node p1343 v0) = p1185 := by grind
              subst e83_0
              have e83_1 : v1 = p1341 := by grind
              subst e83_1
              have e83_2 : v0 = p1342 := by grind
              subst e83_2
              rw [op_c1 hm83]
              show v0 = v0
              rfl
            · have hy84 : c2 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1185))) v1 := c2_intro v1 v0 p1185
              rw [op_c2 hm83 hy84]
              show v0 = v0
              rfl
    · by_cases hm85 : c3 v2 v0
      · obtain ⟨p1363, p1364, p1365, p1366, ea85, eb85⟩ := c3_elim hm85
        have e85_0 : (node (node (node v0 v0) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node v0 v0) p1365)) = v2 := by grind
        subst e85_0
        have e85_1 : v0 = p1363 := by grind
        subst e85_1
        rw [op_c3 hm7 hm46 hm85]
        show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1)
        by_cases hm86 : c1 v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))
        · obtain ⟨p1377, p1378, p1379, ea86, eb86⟩ := c1_elim hm86
          have e86_0 : (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378)))) = v0 := by grind
          subst e86_0
          have e86_1 : (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) = p1377 := by grind
          subst e86_1
          rw [op_c1 hm86]
          show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378)))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (op (node v1 v1) p1378)) v1)
          have hn87 : ¬ c1 (node v1 v1) p1378 := by
            intro h
            obtain ⟨p1389, p1390, p1391, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 (node v1 v1) p1378 := by
            intro h
            obtain ⟨p1392, p1393, p1394, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c3 (node v1 v1) p1378 := by
            intro h
            obtain ⟨p1395, p1396, p1397, p1398, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn87 hn88 hn89]
          show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378)))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378)) v1)
          have hn90 : ¬ c1 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378) := by
            intro h
            obtain ⟨p1399, p1400, p1401, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c2 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378) := by
            intro h
            obtain ⟨p1402, p1403, p1404, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c3 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378) := by
            intro h
            obtain ⟨p1405, p1406, p1407, p1408, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn90 hn91 hn92]
          show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378)))) = (op (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378)) v1)
          have hn93 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378)) v1 := by
            intro h
            obtain ⟨p1409, p1410, p1411, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378)) v1 := by
            intro h
            obtain ⟨p1412, p1413, p1414, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy95 : c3 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))) (node (node v1 v1) p1378)) v1 := c3_intro v1 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) p1378 (node p1378 (node p1379 p1378))
          rw [op_c3 hn93 hn94 hy95]
          show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378)))) = (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1378) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1378 (node p1379 p1378))))
          rfl
        · by_cases hm96 : c2 v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))
          · obtain ⟨p1419, p1420, p1421, ea96, eb96⟩ := c2_elim hm96
            have e96_0 : (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421))) = v0 := by grind
            subst e96_0
            have e96_1 : (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) = p1419 := by grind
            subst e96_1
            rw [op_c2 hm86 hm96]
            show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (op (node v1 v1) p1420)) v1)
            have hn97 : ¬ c1 (node v1 v1) p1420 := by
              intro h
              obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn98 : ¬ c2 (node v1 v1) p1420 := by
              intro h
              obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c3 (node v1 v1) p1420 := by
              intro h
              obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn97 hn98 hn99]
            show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420)) v1)
            have hn100 : ¬ c1 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420) := by
              intro h
              obtain ⟨p1444, p1445, p1446, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c2 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c3 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420) := by
              intro h
              obtain ⟨p1450, p1451, p1452, p1453, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn100 hn101 hn102]
            show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421))) = (op (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420)) v1)
            have hn103 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420)) v1 := by
              intro h
              obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420)) v1 := by
              intro h
              obtain ⟨p1457, p1458, p1459, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy105 : c3 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))) (node (node v1 v1) p1420)) v1 := c3_intro v1 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) p1420 (node p1420 p1421)
            rw [op_c3 hn103 hn104 hy105]
            show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421))) = (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1420) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node p1420 p1421)))
            rfl
          · by_cases hm106 : c3 v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))
            · obtain ⟨p1464, p1465, p1466, p1467, ea106, eb106⟩ := c3_elim hm106
              have e106_0 : (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466)) = v0 := by grind
              subst e106_0
              have e106_1 : (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) = p1464 := by grind
              subst e106_1
              rw [op_c3 hm86 hm96 hm106]
              show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466)) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (op (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1)
              have hn107 : ¬ c1 (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)) := by
                intro h
                obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn108 : ¬ c2 (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)) := by
                intro h
                obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn109 : ¬ c3 (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)) := by
                intro h
                obtain ⟨p1490, p1491, p1492, p1493, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn107 hn108 hn109]
              show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466)) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1)
              have hn110 : ¬ c1 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) := by
                intro h
                obtain ⟨p1494, p1495, p1496, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c2 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) := by
                intro h
                obtain ⟨p1497, p1498, p1499, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn112 : ¬ c3 (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) := by
                intro h
                obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn110 hn111 hn112]
              show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466)) = (op (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1)
              have hn113 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1 := by
                intro h
                obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1 := by
                intro h
                obtain ⟨p1507, p1508, p1509, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy115 : c3 (node (node (node v1 v1) (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))) (node (node v1 v1) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)))) v1 := c3_intro v1 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467)) p1466
              rw [op_c3 hn113 hn114 hy115]
              show (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466)) = (node (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) (node (node (node p1465 p1465) p1466) (node (node p1465 p1465) p1467))) (node (node (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)) (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) p1466))
              rfl
            · rw [op_free hm86 hm96 hm106]
              show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1)
              have hn116 : ¬ c1 (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) := by
                intro h
                obtain ⟨p1514, p1515, p1516, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn117 : ¬ c2 (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) := by
                intro h
                obtain ⟨p1517, p1518, p1519, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn118 : ¬ c3 (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))) := by
                intro h
                obtain ⟨p1520, p1521, p1522, p1523, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn116 hn117 hn118]
              show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1)
              have hn119 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)))) := by
                intro h
                obtain ⟨p1524, p1525, p1526, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn120 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)))) := by
                intro h
                obtain ⟨p1527, p1528, p1529, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn121 : ¬ c3 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366)))) := by
                intro h
                obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn119 hn120 hn121]
              show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1)
              by_cases hm122 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1
              · obtain ⟨p1534, p1535, p1536, ea122, eb122⟩ := c1_elim hm122
                have e122_0 : (node (node p1364 p1364) p1366) = v0 := by grind
                subst e122_0
                have e122_1 : v1 = p1534 := by grind
                subst e122_1
                have e122_2 : (node (node p1364 p1364) p1366) = p1535 := by grind
                subst e122_2
                have e122_3 : (node (node p1364 p1364) p1365) = p1536 := by grind
                subst e122_3
                rw [op_c1 hm122]
                show (node (node p1364 p1364) p1366) = (node (node p1364 p1364) p1366)
                rfl
              · have hy123 : c2 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))))) v1 := c2_intro v1 v0 (node (node (node p1364 p1364) p1365) (node (node p1364 p1364) p1366))
                rw [op_c2 hm122 hy123]
                show v0 = v0
                rfl
      · rw [op_free hm7 hm46 hm85]
        show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (node v2 v0)))) v1)
        have hn124 : ¬ c1 v0 (node v2 v0) := by
          intro h
          obtain ⟨p1559, p1560, p1561, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn125 : ¬ c2 v0 (node v2 v0) := by
          intro h
          obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn126 : ¬ c3 v0 (node v2 v0) := by
          intro h
          obtain ⟨p1565, p1566, p1567, p1568, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn124 hn125 hn126]
        show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 (node v2 v0)))) v1)
        have hn127 : ¬ c1 (node v1 v1) (node v0 (node v2 v0)) := by
          intro h
          obtain ⟨p1569, p1570, p1571, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn128 : ¬ c2 (node v1 v1) (node v0 (node v2 v0)) := by
          intro h
          obtain ⟨p1572, p1573, p1574, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn129 : ¬ c3 (node v1 v1) (node v0 (node v2 v0)) := by
          intro h
          obtain ⟨p1575, p1576, p1577, p1578, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn127 hn128 hn129]
        show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1)
        have hn130 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
          intro h
          obtain ⟨p1579, p1580, p1581, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn131 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
          intro h
          obtain ⟨p1582, p1583, p1584, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn132 : ¬ c3 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
          intro h
          obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn130 hn131 hn132]
        show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1)
        have hy133 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1 := c1_intro v1 v0 v2
        rw [op_c1 hy133]
        show v0 = v0
        rfl

end MDLab.TermModel.Aaa0fd6046a

#print axioms MDLab.TermModel.Aaa0fd6046a.law
