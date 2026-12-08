/-!
# A term model for  x = ((((y*y)*x)*y)*(x*(w*z)))*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A8ac907f429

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

/-- rule 1:  (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) * X0  ->  (node (node (node (node X1 X1) X2) X1) X3) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a)))))) (l (l (l (l a))))) (r (l (l (r (l (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (l (l (l (l (r (l (l a))))))), (r (l (l (r (l (l a)))))), (r (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node X0 X0) X1) X0) (node X1 X2)) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (l (l (l (l a))))) (node (r (l (l a))) (r (r a)))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) X0) (node X1 X2)) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node (node X0 X0) X1) X0) (node X1 X2)) X0 := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a))))) else if c2 a b then (r (l (l a))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l (l a))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op (op v1 v1) v0) v1) (op v0 (op v2 v3))) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (op (node v1 v1) v0) v1) (op v0 (op v2 v3))) v1)
  have hn3 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1011, p1012, p1013, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (node (node v1 v1) v0) v1) (op v0 (op v2 v3))) v1)
  have hn5 : ¬ c1 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1014, p1015, p1016, p1017, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c2 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op v2 v3))) v1)
  by_cases hm7 : c1 v2 v3
  · obtain ⟨p1021, p1022, p1023, p1024, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) = v2 := by grind
    subst e7_0
    have e7_1 : v3 = p1021 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
    by_cases hm8 : c1 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
    · obtain ⟨p1029, p1030, p1031, p1032, ea8, eb8⟩ := c1_elim hm8
      have e8_0 : (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031) = v0 := by grind
      subst e8_0
      have e8_1 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = p1029 := by grind
      subst e8_1
      rw [op_c1 hm8]
      show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)) v1) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) v1)
      have hn9 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)) v1) (node (node (node (node p1030 p1030) p1031) p1030) p1032) := by
        intro h
        obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)) v1) (node (node (node (node p1030 p1030) p1031) p1030) p1032) := by
        intro h
        obtain ⟨p1041, p1042, p1043, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn9 hn10]
      show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)) v1) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) v1)
      have hy11 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)) v1) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) v1 := c1_intro v1 (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1030 p1030) p1031) p1030) p1032) p1031
      rw [op_c1 hy11]
      show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031) = (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1030 p1030) p1031) p1030) p1032)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1031)
      rfl
    · by_cases hm12 : c2 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
      · obtain ⟨p1048, p1049, p1050, ea12, eb12⟩ := c2_elim hm12
        have e12_0 : (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050)) = v0 := by grind
        subst e12_0
        have e12_1 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = p1048 := by grind
        subst e12_1
        rw [op_c2 hm8 hm12]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))) v1) p1049) v1)
        have hn13 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))) v1) p1049 := by
          intro h
          obtain ⟨p1058, p1059, p1060, p1061, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn14 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))) v1) p1049 := by
          intro h
          obtain ⟨p1062, p1063, p1064, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn13 hn14]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))) v1) p1049) v1)
        have hy15 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))) v1) p1049) v1 := c1_intro v1 (node (node (node (node p1022 p1022) p1023) p1022) p1024) p1049 (node p1049 p1050)
        rw [op_c1 hy15]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050)) = (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1049) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1049 p1050))
        rfl
      · rw [op_free hm8 hm12]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
        have hn16 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)) := by
          intro h
          obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)) := by
          intro h
          obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17]
        show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
        have hn18 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1 := by
          intro h
          obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy19 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1 := c2_intro v1 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
        rw [op_c2 hn18 hy19]
        show v0 = v0
        rfl
  · by_cases hm20 : c2 v2 v3
    · obtain ⟨p1083, p1084, p1085, ea20, eb20⟩ := c2_elim hm20
      have e20_0 : (node (node (node (node v3 v3) p1084) v3) (node p1084 p1085)) = v2 := by grind
      subst e20_0
      have e20_1 : v3 = p1083 := by grind
      subst e20_1
      rw [op_c2 hm7 hm20]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 p1084)) v1)
      by_cases hm21 : c1 v0 p1084
      · obtain ⟨p1093, p1094, p1095, p1096, ea21, eb21⟩ := c1_elim hm21
        have e21_0 : (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095) = v0 := by grind
        subst e21_0
        have e21_1 : p1084 = p1093 := by grind
        subst e21_1
        rw [op_c1 hm21]
        show (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095) = (op (op (node (node (node v1 v1) (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)) v1) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) v1)
        have hn22 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)) v1) (node (node (node (node p1094 p1094) p1095) p1094) p1096) := by
          intro h
          obtain ⟨p1105, p1106, p1107, p1108, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)) v1) (node (node (node (node p1094 p1094) p1095) p1094) p1096) := by
          intro h
          obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23]
        show (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095) = (op (node (node (node (node v1 v1) (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)) v1) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) v1)
        have hy24 : c1 (node (node (node (node v1 v1) (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)) v1) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) v1 := c1_intro v1 p1084 (node (node (node (node p1094 p1094) p1095) p1094) p1096) p1095
        rw [op_c1 hy24]
        show (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095) = (node (node (node (node p1084 p1084) (node (node (node (node p1094 p1094) p1095) p1094) p1096)) p1084) p1095)
        rfl
      · by_cases hm25 : c2 v0 p1084
        · obtain ⟨p1116, p1117, p1118, ea25, eb25⟩ := c2_elim hm25
          have e25_0 : (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118)) = v0 := by grind
          subst e25_0
          have e25_1 : p1084 = p1116 := by grind
          subst e25_1
          rw [op_c2 hm21 hm25]
          show (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118)) = (op (op (node (node (node v1 v1) (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))) v1) p1117) v1)
          have hn26 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))) v1) p1117 := by
            intro h
            obtain ⟨p1130, p1131, p1132, p1133, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))) v1) p1117 := by
            intro h
            obtain ⟨p1134, p1135, p1136, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn26 hn27]
          show (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118)) = (op (node (node (node (node v1 v1) (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))) v1) p1117) v1)
          have hy28 : c1 (node (node (node (node v1 v1) (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))) v1) p1117) v1 := c1_intro v1 p1084 p1117 (node p1117 p1118)
          rw [op_c1 hy28]
          show (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118)) = (node (node (node (node p1084 p1084) p1117) p1084) (node p1117 p1118))
          rfl
        · rw [op_free hm21 hm25]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 p1084)) v1)
          have hn29 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 p1084) := by
            intro h
            obtain ⟨p1141, p1142, p1143, p1144, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 p1084) := by
            intro h
            obtain ⟨p1145, p1146, p1147, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn29 hn30]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 p1084)) v1)
          have hn31 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 p1084)) v1 := by
            intro h
            obtain ⟨p1148, p1149, p1150, p1151, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy32 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 p1084)) v1 := c2_intro v1 v0 p1084
          rw [op_c2 hn31 hy32]
          show v0 = v0
          rfl
    · rw [op_free hm7 hm20]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node v2 v3))) v1)
      by_cases hm33 : c1 v0 (node v2 v3)
      · obtain ⟨p1155, p1156, p1157, p1158, ea33, eb33⟩ := c1_elim hm33
        have e33_0 : (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157) = v0 := by grind
        subst e33_0
        have e33_1 : (node v2 v3) = p1155 := by grind
        subst e33_1
        rw [op_c1 hm33]
        show (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)) v1) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) v1)
        have hn34 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)) v1) (node (node (node (node p1156 p1156) p1157) p1156) p1158) := by
          intro h
          obtain ⟨p1170, p1171, p1172, p1173, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)) v1) (node (node (node (node p1156 p1156) p1157) p1156) p1158) := by
          intro h
          obtain ⟨p1174, p1175, p1176, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn34 hn35]
        show (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)) v1) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) v1)
        have hy36 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)) v1) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) v1 := c1_intro v1 (node v2 v3) (node (node (node (node p1156 p1156) p1157) p1156) p1158) p1157
        rw [op_c1 hy36]
        show (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157) = (node (node (node (node (node v2 v3) (node v2 v3)) (node (node (node (node p1156 p1156) p1157) p1156) p1158)) (node v2 v3)) p1157)
        rfl
      · by_cases hm37 : c2 v0 (node v2 v3)
        · obtain ⟨p1181, p1182, p1183, ea37, eb37⟩ := c2_elim hm37
          have e37_0 : (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183)) = v0 := by grind
          subst e37_0
          have e37_1 : (node v2 v3) = p1181 := by grind
          subst e37_1
          rw [op_c2 hm33 hm37]
          show (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183)) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))) v1) p1182) v1)
          have hn38 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))) v1) p1182 := by
            intro h
            obtain ⟨p1198, p1199, p1200, p1201, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))) v1) p1182 := by
            intro h
            obtain ⟨p1202, p1203, p1204, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn38 hn39]
          show (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183)) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))) v1) p1182) v1)
          have hy40 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))) v1) p1182) v1 := c1_intro v1 (node v2 v3) p1182 (node p1182 p1183)
          rw [op_c1 hy40]
          show (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183)) = (node (node (node (node (node v2 v3) (node v2 v3)) p1182) (node v2 v3)) (node p1182 p1183))
          rfl
        · rw [op_free hm33 hm37]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3))) v1)
          have hn41 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3)) := by
            intro h
            obtain ⟨p1209, p1210, p1211, p1212, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3)) := by
            intro h
            obtain ⟨p1213, p1214, p1215, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn41 hn42]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3))) v1)
          have hn43 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3))) v1 := by
            intro h
            obtain ⟨p1216, p1217, p1218, p1219, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy44 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v3))) v1 := c2_intro v1 v0 (node v2 v3)
          rw [op_c2 hn43 hy44]
          show v0 = v0
          rfl

end MDLab.TermModel.A8ac907f429

#print axioms MDLab.TermModel.A8ac907f429.law
