/-!
# A term model for  x = ((((y*y)*x)*y)*(x*((z*x)*y)))*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A6dafd6b0a9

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v0) v1) (op v0 (op (op v2 v0) v1))) v1) := by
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
  show v0 = (op (op (op (op (node v1 v1) v0) v1) (op v0 (op (op v2 v0) v1))) v1)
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
  show v0 = (op (op (op (node (node v1 v1) v0) v1) (op v0 (op (op v2 v0) v1))) v1)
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
  show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op (op v2 v0) v1))) v1)
  by_cases hm7 : c1 v2 v0
  · obtain ⟨p1021, p1022, p1023, p1024, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node (node v0 v0) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v0) p1023) = v2 := by grind
    subst e7_0
    have e7_1 : v0 = p1021 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1)
    by_cases hm8 : c1 (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1
    · obtain ⟨p1029, p1030, p1031, p1032, ea8, eb8⟩ := c1_elim hm8
      have e8_0 : p1022 = v1 := by grind
      subst e8_0
      have e8_1 : (node (node (node (node p1030 p1030) p1024) p1030) p1032) = p1023 := by grind
      subst e8_1
      have e8_2 : p1022 = p1029 := by grind
      subst e8_2
      have e8_3 : p1024 = p1031 := by grind
      subst e8_3
      rw [op_c1 hm8]
      show v0 = (op (op (node (node (node p1022 p1022) v0) p1022) (op v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032))) p1022)
      by_cases hm9 : c1 v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032)
      · obtain ⟨p1037, p1038, p1039, p1040, ea9, eb9⟩ := c1_elim hm9
        have e9_0 : (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039) = v0 := by grind
        subst e9_0
        have e9_1 : (node (node (node (node p1030 p1030) p1024) p1030) p1032) = p1037 := by grind
        subst e9_1
        rw [op_c1 hm9]
        show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039) = (op (op (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)) p1022) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) p1022)
        have hn10 : ¬ c1 (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)) p1022) (node (node (node (node p1038 p1038) p1039) p1038) p1040) := by
          intro h
          obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn11 : ¬ c2 (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)) p1022) (node (node (node (node p1038 p1038) p1039) p1038) p1040) := by
          intro h
          obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn10 hn11]
        show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039) = (op (node (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)) p1022) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) p1022)
        have hy12 : c1 (node (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)) p1022) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) p1022 := c1_intro p1022 (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1038 p1038) p1039) p1038) p1040) p1039
        rw [op_c1 hy12]
        show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039) = (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1039)
        rfl
      · by_cases hm13 : c2 v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032)
        · obtain ⟨p1056, p1057, p1058, ea13, eb13⟩ := c2_elim hm13
          have e13_0 : (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058)) = v0 := by grind
          subst e13_0
          have e13_1 : (node (node (node (node p1030 p1030) p1024) p1030) p1032) = p1056 := by grind
          subst e13_1
          rw [op_c2 hm9 hm13]
          show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058)) = (op (op (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))) p1022) p1057) p1022)
          have hn14 : ¬ c1 (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))) p1022) p1057 := by
            intro h
            obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn15 : ¬ c2 (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))) p1022) p1057 := by
            intro h
            obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn14 hn15]
          show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058)) = (op (node (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))) p1022) p1057) p1022)
          have hy16 : c1 (node (node (node (node p1022 p1022) (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))) p1022) p1057) p1022 := c1_intro p1022 (node (node (node (node p1030 p1030) p1024) p1030) p1032) p1057 (node p1057 p1058)
          rw [op_c1 hy16]
          show (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058)) = (node (node (node (node (node (node (node (node p1030 p1030) p1024) p1030) p1032) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) p1057) (node (node (node (node p1030 p1030) p1024) p1030) p1032)) (node p1057 p1058))
          rfl
        · rw [op_free hm9 hm13]
          show v0 = (op (op (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032))) p1022)
          have hn17 : ¬ c1 (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032)) := by
            intro h
            obtain ⟨p1077, p1078, p1079, p1080, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn18 : ¬ c2 (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032)) := by
            intro h
            obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn17 hn18]
          show v0 = (op (node (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032))) p1022)
          have hn19 : ¬ c1 (node (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032))) p1022 := by
            intro h
            obtain ⟨p1084, p1085, p1086, p1087, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy20 : c2 (node (node (node (node p1022 p1022) v0) p1022) (node v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032))) p1022 := c2_intro p1022 v0 (node (node (node (node p1030 p1030) p1024) p1030) p1032)
          rw [op_c2 hn19 hy20]
          show v0 = v0
          rfl
    · by_cases hm21 : c2 (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1
      · obtain ⟨p1091, p1092, p1093, ea21, eb21⟩ := c2_elim hm21
        have e21_0 : p1022 = v1 := by grind
        subst e21_0
        have e21_1 : (node p1023 p1093) = p1024 := by grind
        subst e21_1
        have e21_2 : p1022 = p1091 := by grind
        subst e21_2
        have e21_3 : p1023 = p1092 := by grind
        subst e21_3
        rw [op_c2 hm8 hm21]
        show v0 = (op (op (node (node (node p1022 p1022) v0) p1022) (op v0 p1023)) p1022)
        by_cases hm22 : c1 v0 p1023
        · obtain ⟨p1101, p1102, p1103, p1104, ea22, eb22⟩ := c1_elim hm22
          have e22_0 : (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103) = v0 := by grind
          subst e22_0
          have e22_1 : p1023 = p1101 := by grind
          subst e22_1
          rw [op_c1 hm22]
          show (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103) = (op (op (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)) p1022) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1022)
          have hn23 : ¬ c1 (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)) p1022) (node (node (node (node p1102 p1102) p1103) p1102) p1104) := by
            intro h
            obtain ⟨p1113, p1114, p1115, p1116, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn24 : ¬ c2 (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)) p1022) (node (node (node (node p1102 p1102) p1103) p1102) p1104) := by
            intro h
            obtain ⟨p1117, p1118, p1119, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn23 hn24]
          show (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103) = (op (node (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)) p1022) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1022)
          have hy25 : c1 (node (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)) p1022) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1022 := c1_intro p1022 p1023 (node (node (node (node p1102 p1102) p1103) p1102) p1104) p1103
          rw [op_c1 hy25]
          show (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103) = (node (node (node (node p1023 p1023) (node (node (node (node p1102 p1102) p1103) p1102) p1104)) p1023) p1103)
          rfl
        · by_cases hm26 : c2 v0 p1023
          · obtain ⟨p1124, p1125, p1126, ea26, eb26⟩ := c2_elim hm26
            have e26_0 : (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126)) = v0 := by grind
            subst e26_0
            have e26_1 : p1023 = p1124 := by grind
            subst e26_1
            rw [op_c2 hm22 hm26]
            show (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126)) = (op (op (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))) p1022) p1125) p1022)
            have hn27 : ¬ c1 (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))) p1022) p1125 := by
              intro h
              obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn28 : ¬ c2 (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))) p1022) p1125 := by
              intro h
              obtain ⟨p1142, p1143, p1144, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn27 hn28]
            show (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126)) = (op (node (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))) p1022) p1125) p1022)
            have hy29 : c1 (node (node (node (node p1022 p1022) (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))) p1022) p1125) p1022 := c1_intro p1022 p1023 p1125 (node p1125 p1126)
            rw [op_c1 hy29]
            show (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126)) = (node (node (node (node p1023 p1023) p1125) p1023) (node p1125 p1126))
            rfl
          · rw [op_free hm22 hm26]
            show v0 = (op (op (node (node (node p1022 p1022) v0) p1022) (node v0 p1023)) p1022)
            have hn30 : ¬ c1 (node (node (node p1022 p1022) v0) p1022) (node v0 p1023) := by
              intro h
              obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn31 : ¬ c2 (node (node (node p1022 p1022) v0) p1022) (node v0 p1023) := by
              intro h
              obtain ⟨p1153, p1154, p1155, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn30 hn31]
            show v0 = (op (node (node (node (node p1022 p1022) v0) p1022) (node v0 p1023)) p1022)
            have hn32 : ¬ c1 (node (node (node (node p1022 p1022) v0) p1022) (node v0 p1023)) p1022 := by
              intro h
              obtain ⟨p1156, p1157, p1158, p1159, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy33 : c2 (node (node (node (node p1022 p1022) v0) p1022) (node v0 p1023)) p1022 := c2_intro p1022 v0 p1023
            rw [op_c2 hn32 hy33]
            show v0 = v0
            rfl
      · rw [op_free hm8 hm21]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1)
        by_cases hm34 : c1 v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)
        · obtain ⟨p1163, p1164, p1165, p1166, ea34, eb34⟩ := c1_elim hm34
          have e34_0 : (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165) = v0 := by grind
          subst e34_0
          have e34_1 : (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) = p1163 := by grind
          subst e34_1
          rw [op_c1 hm34]
          show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) v1)
          have hn35 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166) := by
            intro h
            obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166) := by
            intro h
            obtain ⟨p1182, p1183, p1184, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn35 hn36]
          show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) v1)
          have hy37 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) v1 := c1_intro v1 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node p1164 p1164) p1165) p1164) p1166) p1165
          rw [op_c1 hy37]
          show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165) = (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node (node (node (node p1164 p1164) p1165) p1164) p1166)) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1165)
          rfl
        · by_cases hm38 : c2 v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)
          · obtain ⟨p1189, p1190, p1191, ea38, eb38⟩ := c2_elim hm38
            have e38_0 : (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191)) = v0 := by grind
            subst e38_0
            have e38_1 : (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) = p1189 := by grind
            subst e38_1
            rw [op_c2 hm34 hm38]
            show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))) v1) p1190) v1)
            have hn39 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))) v1) p1190 := by
              intro h
              obtain ⟨p1206, p1207, p1208, p1209, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn40 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))) v1) p1190 := by
              intro h
              obtain ⟨p1210, p1211, p1212, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn39 hn40]
            show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))) v1) p1190) v1)
            have hy41 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))) v1) p1190) v1 := c1_intro v1 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) p1190 (node p1190 p1191)
            rw [op_c1 hy41]
            show (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191)) = (node (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) p1190) (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) (node p1190 p1191))
            rfl
          · rw [op_free hm34 hm38]
            show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1)
            have hn42 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) := by
              intro h
              obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn43 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)) := by
              intro h
              obtain ⟨p1221, p1222, p1223, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn42 hn43]
            show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1)
            have hn44 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1 := by
              intro h
              obtain ⟨p1224, p1225, p1226, p1227, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy45 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1))) v1 := c2_intro v1 v0 (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) v1)
            rw [op_c2 hn44 hy45]
            show v0 = v0
            rfl
  · by_cases hm46 : c2 v2 v0
    · obtain ⟨p1231, p1232, p1233, ea46, eb46⟩ := c2_elim hm46
      have e46_0 : (node (node (node (node v0 v0) p1232) v0) (node p1232 p1233)) = v2 := by grind
      subst e46_0
      have e46_1 : v0 = p1231 := by grind
      subst e46_1
      rw [op_c2 hm7 hm46]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op p1232 v1))) v1)
      by_cases hm47 : c1 p1232 v1
      · obtain ⟨p1241, p1242, p1243, p1244, ea47, eb47⟩ := c1_elim hm47
        have e47_0 : (node (node (node (node v1 v1) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) v1) p1243) = p1232 := by grind
        subst e47_0
        have e47_1 : v1 = p1241 := by grind
        subst e47_1
        rw [op_c1 hm47]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244))) v1)
        by_cases hm48 : c1 v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244)
        · obtain ⟨p1253, p1254, p1255, p1256, ea48, eb48⟩ := c1_elim hm48
          have e48_0 : (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255) = v0 := by grind
          subst e48_0
          have e48_1 : (node (node (node (node p1242 p1242) p1243) p1242) p1244) = p1253 := by grind
          subst e48_1
          rw [op_c1 hm48]
          show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)) v1) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) v1)
          have hn49 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)) v1) (node (node (node (node p1254 p1254) p1255) p1254) p1256) := by
            intro h
            obtain ⟨p1265, p1266, p1267, p1268, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)) v1) (node (node (node (node p1254 p1254) p1255) p1254) p1256) := by
            intro h
            obtain ⟨p1269, p1270, p1271, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50]
          show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)) v1) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) v1)
          have hy51 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)) v1) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) v1 := c1_intro v1 (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1254 p1254) p1255) p1254) p1256) p1255
          rw [op_c1 hy51]
          show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255) = (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node (node (node (node p1254 p1254) p1255) p1254) p1256)) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1255)
          rfl
        · by_cases hm52 : c2 v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244)
          · obtain ⟨p1276, p1277, p1278, ea52, eb52⟩ := c2_elim hm52
            have e52_0 : (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278)) = v0 := by grind
            subst e52_0
            have e52_1 : (node (node (node (node p1242 p1242) p1243) p1242) p1244) = p1276 := by grind
            subst e52_1
            rw [op_c2 hm48 hm52]
            show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))) v1) p1277) v1)
            have hn53 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))) v1) p1277 := by
              intro h
              obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn54 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))) v1) p1277 := by
              intro h
              obtain ⟨p1294, p1295, p1296, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn53 hn54]
            show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))) v1) p1277) v1)
            have hy55 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))) v1) p1277) v1 := c1_intro v1 (node (node (node (node p1242 p1242) p1243) p1242) p1244) p1277 (node p1277 p1278)
            rw [op_c1 hy55]
            show (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278)) = (node (node (node (node (node (node (node (node p1242 p1242) p1243) p1242) p1244) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) p1277) (node (node (node (node p1242 p1242) p1243) p1242) p1244)) (node p1277 p1278))
            rfl
          · rw [op_free hm48 hm52]
            show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244))) v1)
            have hn56 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244)) := by
              intro h
              obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn57 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244)) := by
              intro h
              obtain ⟨p1305, p1306, p1307, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn56 hn57]
            show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244))) v1)
            have hn58 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244))) v1 := by
              intro h
              obtain ⟨p1308, p1309, p1310, p1311, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy59 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244))) v1 := c2_intro v1 v0 (node (node (node (node p1242 p1242) p1243) p1242) p1244)
            rw [op_c2 hn58 hy59]
            show v0 = v0
            rfl
      · by_cases hm60 : c2 p1232 v1
        · obtain ⟨p1315, p1316, p1317, ea60, eb60⟩ := c2_elim hm60
          have e60_0 : (node (node (node (node v1 v1) p1316) v1) (node p1316 p1317)) = p1232 := by grind
          subst e60_0
          have e60_1 : v1 = p1315 := by grind
          subst e60_1
          rw [op_c2 hm47 hm60]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 p1316)) v1)
          by_cases hm61 : c1 v0 p1316
          · obtain ⟨p1329, p1330, p1331, p1332, ea61, eb61⟩ := c1_elim hm61
            have e61_0 : (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331) = v0 := by grind
            subst e61_0
            have e61_1 : p1316 = p1329 := by grind
            subst e61_1
            rw [op_c1 hm61]
            show (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331) = (op (op (node (node (node v1 v1) (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)) v1) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) v1)
            have hn62 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)) v1) (node (node (node (node p1330 p1330) p1331) p1330) p1332) := by
              intro h
              obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn63 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)) v1) (node (node (node (node p1330 p1330) p1331) p1330) p1332) := by
              intro h
              obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn62 hn63]
            show (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331) = (op (node (node (node (node v1 v1) (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)) v1) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) v1)
            have hy64 : c1 (node (node (node (node v1 v1) (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)) v1) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) v1 := c1_intro v1 p1316 (node (node (node (node p1330 p1330) p1331) p1330) p1332) p1331
            rw [op_c1 hy64]
            show (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331) = (node (node (node (node p1316 p1316) (node (node (node (node p1330 p1330) p1331) p1330) p1332)) p1316) p1331)
            rfl
          · by_cases hm65 : c2 v0 p1316
            · obtain ⟨p1356, p1357, p1358, ea65, eb65⟩ := c2_elim hm65
              have e65_0 : (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358)) = v0 := by grind
              subst e65_0
              have e65_1 : p1316 = p1356 := by grind
              subst e65_1
              rw [op_c2 hm61 hm65]
              show (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358)) = (op (op (node (node (node v1 v1) (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))) v1) p1357) v1)
              have hn66 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))) v1) p1357 := by
                intro h
                obtain ⟨p1374, p1375, p1376, p1377, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn67 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))) v1) p1357 := by
                intro h
                obtain ⟨p1378, p1379, p1380, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn66 hn67]
              show (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358)) = (op (node (node (node (node v1 v1) (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))) v1) p1357) v1)
              have hy68 : c1 (node (node (node (node v1 v1) (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))) v1) p1357) v1 := c1_intro v1 p1316 p1357 (node p1357 p1358)
              rw [op_c1 hy68]
              show (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358)) = (node (node (node (node p1316 p1316) p1357) p1316) (node p1357 p1358))
              rfl
            · rw [op_free hm61 hm65]
              show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 p1316)) v1)
              have hn69 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 p1316) := by
                intro h
                obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn70 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 p1316) := by
                intro h
                obtain ⟨p1389, p1390, p1391, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn69 hn70]
              show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 p1316)) v1)
              have hn71 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 p1316)) v1 := by
                intro h
                obtain ⟨p1392, p1393, p1394, p1395, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy72 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 p1316)) v1 := c2_intro v1 v0 p1316
              rw [op_c2 hn71 hy72]
              show v0 = v0
              rfl
        · rw [op_free hm47 hm60]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node p1232 v1))) v1)
          by_cases hm73 : c1 v0 (node p1232 v1)
          · obtain ⟨p1399, p1400, p1401, p1402, ea73, eb73⟩ := c1_elim hm73
            have e73_0 : (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401) = v0 := by grind
            subst e73_0
            have e73_1 : (node p1232 v1) = p1399 := by grind
            subst e73_1
            rw [op_c1 hm73]
            show (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401) = (op (op (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)) v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) v1)
            have hn74 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)) v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402) := by
              intro h
              obtain ⟨p1418, p1419, p1420, p1421, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)) v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402) := by
              intro h
              obtain ⟨p1422, p1423, p1424, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn74 hn75]
            show (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401) = (op (node (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)) v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) v1)
            have hy76 : c1 (node (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)) v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) v1 := c1_intro v1 (node p1232 v1) (node (node (node (node p1400 p1400) p1401) p1400) p1402) p1401
            rw [op_c1 hy76]
            show (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401) = (node (node (node (node (node p1232 v1) (node p1232 v1)) (node (node (node (node p1400 p1400) p1401) p1400) p1402)) (node p1232 v1)) p1401)
            rfl
          · by_cases hm77 : c2 v0 (node p1232 v1)
            · obtain ⟨p1429, p1430, p1431, ea77, eb77⟩ := c2_elim hm77
              have e77_0 : (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431)) = v0 := by grind
              subst e77_0
              have e77_1 : (node p1232 v1) = p1429 := by grind
              subst e77_1
              rw [op_c2 hm73 hm77]
              show (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431)) = (op (op (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))) v1) p1430) v1)
              have hn78 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))) v1) p1430 := by
                intro h
                obtain ⟨p1450, p1451, p1452, p1453, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn79 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))) v1) p1430 := by
                intro h
                obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn78 hn79]
              show (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431)) = (op (node (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))) v1) p1430) v1)
              have hy80 : c1 (node (node (node (node v1 v1) (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))) v1) p1430) v1 := c1_intro v1 (node p1232 v1) p1430 (node p1430 p1431)
              rw [op_c1 hy80]
              show (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431)) = (node (node (node (node (node p1232 v1) (node p1232 v1)) p1430) (node p1232 v1)) (node p1430 p1431))
              rfl
            · rw [op_free hm73 hm77]
              show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1))) v1)
              have hn81 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1)) := by
                intro h
                obtain ⟨p1461, p1462, p1463, p1464, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn82 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1)) := by
                intro h
                obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn81 hn82]
              show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1))) v1)
              have hn83 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1))) v1 := by
                intro h
                obtain ⟨p1468, p1469, p1470, p1471, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy84 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node p1232 v1))) v1 := c2_intro v1 v0 (node p1232 v1)
              rw [op_c2 hn83 hy84]
              show v0 = v0
              rfl
    · rw [op_free hm7 hm46]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op (node v2 v0) v1))) v1)
      by_cases hm85 : c1 (node v2 v0) v1
      · obtain ⟨p1475, p1476, p1477, p1478, ea85, eb85⟩ := c1_elim hm85
        have e85_0 : (node (node (node v1 v1) (node (node (node (node p1476 p1476) v0) p1476) p1478)) v1) = v2 := by grind
        subst e85_0
        have e85_1 : v1 = p1475 := by grind
        subst e85_1
        have e85_2 : v0 = p1477 := by grind
        subst e85_2
        rw [op_c1 hm85]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node p1476 p1476) v0) p1476) p1478))) v1)
        have hn86 : ¬ c1 v0 (node (node (node (node p1476 p1476) v0) p1476) p1478) := by
          intro h
          obtain ⟨p1490, p1491, p1492, p1493, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c2 v0 (node (node (node (node p1476 p1476) v0) p1476) p1478) := by
          intro h
          obtain ⟨p1494, p1495, p1496, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn86 hn87]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478))) v1)
        have hn88 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478)) := by
          intro h
          obtain ⟨p1497, p1498, p1499, p1500, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478)) := by
          intro h
          obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn88 hn89]
        show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478))) v1)
        have hn90 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478))) v1 := by
          intro h
          obtain ⟨p1504, p1505, p1506, p1507, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy91 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1476 p1476) v0) p1476) p1478))) v1 := c2_intro v1 v0 (node (node (node (node p1476 p1476) v0) p1476) p1478)
        rw [op_c2 hn90 hy91]
        show v0 = v0
        rfl
      · by_cases hm92 : c2 (node v2 v0) v1
        · obtain ⟨p1511, p1512, p1513, ea92, eb92⟩ := c2_elim hm92
          have e92_0 : (node p1512 p1513) = v0 := by grind
          subst e92_0
          have e92_1 : (node (node (node v1 v1) p1512) v1) = v2 := by grind
          subst e92_1
          have e92_2 : v1 = p1511 := by grind
          subst e92_2
          rw [op_c2 hm85 hm92]
          show (node p1512 p1513) = (op (op (node (node (node v1 v1) (node p1512 p1513)) v1) (op (node p1512 p1513) p1512)) v1)
          have hn93 : ¬ c1 (node p1512 p1513) p1512 := by
            intro h
            obtain ⟨p1528, p1529, p1530, p1531, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c2 (node p1512 p1513) p1512 := by
            intro h
            obtain ⟨p1532, p1533, p1534, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn93 hn94]
          show (node p1512 p1513) = (op (op (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512)) v1)
          have hn95 : ¬ c1 (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512) := by
            intro h
            obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c2 (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512) := by
            intro h
            obtain ⟨p1539, p1540, p1541, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn95 hn96]
          show (node p1512 p1513) = (op (node (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512)) v1)
          have hn97 : ¬ c1 (node (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512)) v1 := by
            intro h
            obtain ⟨p1542, p1543, p1544, p1545, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy98 : c2 (node (node (node (node v1 v1) (node p1512 p1513)) v1) (node (node p1512 p1513) p1512)) v1 := c2_intro v1 (node p1512 p1513) p1512
          rw [op_c2 hn97 hy98]
          show (node p1512 p1513) = (node p1512 p1513)
          rfl
        · rw [op_free hm85 hm92]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node v2 v0) v1))) v1)
          have hn99 : ¬ c1 v0 (node (node v2 v0) v1) := by
            intro h
            obtain ⟨p1549, p1550, p1551, p1552, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 v0 (node (node v2 v0) v1) := by
            intro h
            obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn99 hn100]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1))) v1)
          have hn101 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1)) := by
            intro h
            obtain ⟨p1556, p1557, p1558, p1559, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1)) := by
            intro h
            obtain ⟨p1560, p1561, p1562, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn101 hn102]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1))) v1)
          have hn103 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1))) v1 := by
            intro h
            obtain ⟨p1563, p1564, p1565, p1566, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy104 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node v2 v0) v1))) v1 := c2_intro v1 v0 (node (node v2 v0) v1)
          rw [op_c2 hn103 hy104]
          show v0 = v0
          rfl

end MDLab.TermModel.A6dafd6b0a9

#print axioms MDLab.TermModel.A6dafd6b0a9.law
