/-!
# A term model for  x = ((((y*y)*x)*y)*(x*(w*(w*z))))*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ab21d1e652d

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op (op v1 v1) v0) v1) (op v0 (op v2 (op v2 v3)))) v1) := by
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
  show v0 = (op (op (op (op (node v1 v1) v0) v1) (op v0 (op v2 (op v2 v3)))) v1)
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
  show v0 = (op (op (op (node (node v1 v1) v0) v1) (op v0 (op v2 (op v2 v3)))) v1)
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
  show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op v2 (op v2 v3)))) v1)
  by_cases hm7 : c1 v2 v3
  · obtain ⟨p1021, p1022, p1023, p1024, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) = v2 := by grind
    subst e7_0
    have e7_1 : v3 = p1021 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1)
    by_cases hm8 : c1 (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)
    · obtain ⟨p1029, p1030, p1031, p1032, ea8, eb8⟩ := c1_elim hm8
      have e8_0 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = v3 := by grind
      subst e8_0
      have e8_1 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = p1029 := by grind
      subst e8_1
      have e8_2 : p1022 = p1030 := by grind
      subst e8_2
      have e8_3 : p1023 = p1031 := by grind
      subst e8_3
      have e8_4 : p1024 = p1032 := by grind
      subst e8_4
      rw [op_c1 hm8]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
      by_cases hm9 : c1 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
      · obtain ⟨p1037, p1038, p1039, p1040, ea9, eb9⟩ := c1_elim hm9
        have e9_0 : (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039) = v0 := by grind
        subst e9_0
        have e9_1 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = p1037 := by grind
        subst e9_1
        rw [op_c1 hm9]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)) v1) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) v1)
        have hn10 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)) v1) (node (node (node (node p1038 p1038) p1039) p1038) p1040) := by
          intro h
          obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn11 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)) v1) (node (node (node (node p1038 p1038) p1039) p1038) p1040) := by
          intro h
          obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn10 hn11]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)) v1) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) v1)
        have hy12 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)) v1) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) v1 := c1_intro v1 (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1038 p1038) p1039) p1038) p1040) p1039
        rw [op_c1 hy12]
        show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039) = (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1038 p1038) p1039) p1038) p1040)) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1039)
        rfl
      · by_cases hm13 : c2 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
        · obtain ⟨p1056, p1057, p1058, ea13, eb13⟩ := c2_elim hm13
          have e13_0 : (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058)) = v0 := by grind
          subst e13_0
          have e13_1 : (node (node (node (node p1022 p1022) p1023) p1022) p1024) = p1056 := by grind
          subst e13_1
          rw [op_c2 hm9 hm13]
          show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))) v1) p1057) v1)
          have hn14 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))) v1) p1057 := by
            intro h
            obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn15 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))) v1) p1057 := by
            intro h
            obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn14 hn15]
          show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))) v1) p1057) v1)
          have hy16 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))) v1) p1057) v1 := c1_intro v1 (node (node (node (node p1022 p1022) p1023) p1022) p1024) p1057 (node p1057 p1058)
          rw [op_c1 hy16]
          show (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058)) = (node (node (node (node (node (node (node (node p1022 p1022) p1023) p1022) p1024) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1057) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node p1057 p1058))
          rfl
        · rw [op_free hm9 hm13]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
          have hn17 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)) := by
            intro h
            obtain ⟨p1077, p1078, p1079, p1080, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn18 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)) := by
            intro h
            obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn17 hn18]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1)
          have hn19 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1 := by
            intro h
            obtain ⟨p1084, p1085, p1086, p1087, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy20 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024))) v1 := c2_intro v1 v0 (node (node (node (node p1022 p1022) p1023) p1022) p1024)
          rw [op_c2 hn19 hy20]
          show v0 = v0
          rfl
    · have hn21 : ¬ c2 (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024) := by
        intro h
        obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm8 hn21]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1)
      by_cases hm22 : c1 v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))
      · obtain ⟨p1094, p1095, p1096, p1097, ea22, eb22⟩ := c1_elim hm22
        have e22_0 : (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096) = v0 := by grind
        subst e22_0
        have e22_1 : (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) = p1094 := by grind
        subst e22_1
        rw [op_c1 hm22]
        show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)) v1) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) v1)
        have hn23 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)) v1) (node (node (node (node p1095 p1095) p1096) p1095) p1097) := by
          intro h
          obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)) v1) (node (node (node (node p1095 p1095) p1096) p1095) p1097) := by
          intro h
          obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn23 hn24]
        show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)) v1) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) v1)
        have hy25 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)) v1) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) v1 := c1_intro v1 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node p1095 p1095) p1096) p1095) p1097) p1096
        rw [op_c1 hy25]
        show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096) = (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node (node (node (node p1095 p1095) p1096) p1095) p1097)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1096)
        rfl
      · by_cases hm26 : c2 v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))
        · obtain ⟨p1117, p1118, p1119, ea26, eb26⟩ := c2_elim hm26
          have e26_0 : (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119)) = v0 := by grind
          subst e26_0
          have e26_1 : (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) = p1117 := by grind
          subst e26_1
          rw [op_c2 hm22 hm26]
          show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))) v1) p1118) v1)
          have hn27 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))) v1) p1118 := by
            intro h
            obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))) v1) p1118 := by
            intro h
            obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn27 hn28]
          show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))) v1) p1118) v1)
          have hy29 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))) v1) p1118) v1 := c1_intro v1 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) p1118 (node p1118 p1119)
          rw [op_c1 hy29]
          show (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119)) = (node (node (node (node (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) p1118) (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) (node p1118 p1119))
          rfl
        · rw [op_free hm22 hm26]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1)
          have hn30 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) := by
            intro h
            obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))) := by
            intro h
            obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn30 hn31]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1)
          have hn32 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1 := by
            intro h
            obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy33 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024)))) v1 := c2_intro v1 v0 (node (node (node (node (node v3 v3) (node (node (node (node p1022 p1022) p1023) p1022) p1024)) v3) p1023) (node (node (node (node p1022 p1022) p1023) p1022) p1024))
          rw [op_c2 hn32 hy33]
          show v0 = v0
          rfl
  · by_cases hm34 : c2 v2 v3
    · obtain ⟨p1156, p1157, p1158, ea34, eb34⟩ := c2_elim hm34
      have e34_0 : (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) = v2 := by grind
      subst e34_0
      have e34_1 : v3 = p1156 := by grind
      subst e34_1
      rw [op_c2 hm7 hm34]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1)
      have hn35 : ¬ c1 (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157 := by
        intro h
        obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm36 : c2 (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157
      · obtain ⟨p1170, p1171, p1172, ea36, eb36⟩ := c2_elim hm36
        have e36_0 : v3 = p1157 := by grind
        subst e36_0
        have e36_1 : v3 = p1170 := by grind
        subst e36_1
        have e36_2 : v3 = p1171 := by grind
        subst e36_2
        have e36_3 : p1158 = p1172 := by grind
        subst e36_3
        rw [op_c2 hn35 hm36]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 v3)) v1)
        by_cases hm37 : c1 v0 v3
        · obtain ⟨p1180, p1181, p1182, p1183, ea37, eb37⟩ := c1_elim hm37
          have e37_0 : (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182) = v0 := by grind
          subst e37_0
          have e37_1 : v3 = p1180 := by grind
          subst e37_1
          rw [op_c1 hm37]
          show (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182) = (op (op (node (node (node v1 v1) (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)) v1) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v1)
          have hn38 : ¬ c1 (node (node (node v1 v1) (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)) v1) (node (node (node (node p1181 p1181) p1182) p1181) p1183) := by
            intro h
            obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c2 (node (node (node v1 v1) (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)) v1) (node (node (node (node p1181 p1181) p1182) p1181) p1183) := by
            intro h
            obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn38 hn39]
          show (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182) = (op (node (node (node (node v1 v1) (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)) v1) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v1)
          have hy40 : c1 (node (node (node (node v1 v1) (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)) v1) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v1 := c1_intro v1 v3 (node (node (node (node p1181 p1181) p1182) p1181) p1183) p1182
          rw [op_c1 hy40]
          show (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182) = (node (node (node (node v3 v3) (node (node (node (node p1181 p1181) p1182) p1181) p1183)) v3) p1182)
          rfl
        · by_cases hm41 : c2 v0 v3
          · obtain ⟨p1203, p1204, p1205, ea41, eb41⟩ := c2_elim hm41
            have e41_0 : (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205)) = v0 := by grind
            subst e41_0
            have e41_1 : v3 = p1203 := by grind
            subst e41_1
            rw [op_c2 hm37 hm41]
            show (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205)) = (op (op (node (node (node v1 v1) (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))) v1) p1204) v1)
            have hn42 : ¬ c1 (node (node (node v1 v1) (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))) v1) p1204 := by
              intro h
              obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn43 : ¬ c2 (node (node (node v1 v1) (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))) v1) p1204 := by
              intro h
              obtain ⟨p1221, p1222, p1223, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn42 hn43]
            show (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205)) = (op (node (node (node (node v1 v1) (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))) v1) p1204) v1)
            have hy44 : c1 (node (node (node (node v1 v1) (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))) v1) p1204) v1 := c1_intro v1 v3 p1204 (node p1204 p1205)
            rw [op_c1 hy44]
            show (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205)) = (node (node (node (node v3 v3) p1204) v3) (node p1204 p1205))
            rfl
          · rw [op_free hm37 hm41]
            show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 v3)) v1)
            have hn45 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 v3) := by
              intro h
              obtain ⟨p1228, p1229, p1230, p1231, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn46 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 v3) := by
              intro h
              obtain ⟨p1232, p1233, p1234, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn45 hn46]
            show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 v3)) v1)
            have hn47 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 v3)) v1 := by
              intro h
              obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy48 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 v3)) v1 := c2_intro v1 v0 v3
            rw [op_c2 hn47 hy48]
            show v0 = v0
            rfl
      · rw [op_free hn35 hm36]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1)
        by_cases hm49 : c1 v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)
        · obtain ⟨p1242, p1243, p1244, p1245, ea49, eb49⟩ := c1_elim hm49
          have e49_0 : (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244) = v0 := by grind
          subst e49_0
          have e49_1 : (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) = p1242 := by grind
          subst e49_1
          rw [op_c1 hm49]
          show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)) v1) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) v1)
          have hn50 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)) v1) (node (node (node (node p1243 p1243) p1244) p1243) p1245) := by
            intro h
            obtain ⟨p1257, p1258, p1259, p1260, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)) v1) (node (node (node (node p1243 p1243) p1244) p1243) p1245) := by
            intro h
            obtain ⟨p1261, p1262, p1263, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn50 hn51]
          show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)) v1) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) v1)
          have hy52 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)) v1) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) v1 := c1_intro v1 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node p1243 p1243) p1244) p1243) p1245) p1244
          rw [op_c1 hy52]
          show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244) = (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node (node (node (node p1243 p1243) p1244) p1243) p1245)) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1244)
          rfl
        · by_cases hm53 : c2 v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)
          · obtain ⟨p1268, p1269, p1270, ea53, eb53⟩ := c2_elim hm53
            have e53_0 : (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270)) = v0 := by grind
            subst e53_0
            have e53_1 : (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) = p1268 := by grind
            subst e53_1
            rw [op_c2 hm49 hm53]
            show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))) v1) p1269) v1)
            have hn54 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))) v1) p1269 := by
              intro h
              obtain ⟨p1285, p1286, p1287, p1288, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn55 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))) v1) p1269 := by
              intro h
              obtain ⟨p1289, p1290, p1291, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn54 hn55]
            show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))) v1) p1269) v1)
            have hy56 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))) v1) p1269) v1 := c1_intro v1 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) p1269 (node p1269 p1270)
            rw [op_c1 hy56]
            show (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270)) = (node (node (node (node (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) p1269) (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) (node p1269 p1270))
            rfl
          · rw [op_free hm49 hm53]
            show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1)
            have hn57 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) := by
              intro h
              obtain ⟨p1296, p1297, p1298, p1299, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn58 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)) := by
              intro h
              obtain ⟨p1300, p1301, p1302, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn57 hn58]
            show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1)
            have hn59 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1 := by
              intro h
              obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy60 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157))) v1 := c2_intro v1 v0 (node (node (node (node (node v3 v3) p1157) v3) (node p1157 p1158)) p1157)
            rw [op_c2 hn59 hy60]
            show v0 = v0
            rfl
    · rw [op_free hm7 hm34]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op v2 (node v2 v3)))) v1)
      have hn61 : ¬ c1 v2 (node v2 v3) := by
        intro h
        obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c2 v2 (node v2 v3) := by
        intro h
        obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn61 hn62]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node v2 (node v2 v3)))) v1)
      by_cases hm63 : c1 v0 (node v2 (node v2 v3))
      · obtain ⟨p1317, p1318, p1319, p1320, ea63, eb63⟩ := c1_elim hm63
        have e63_0 : (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319) = v0 := by grind
        subst e63_0
        have e63_1 : (node v2 (node v2 v3)) = p1317 := by grind
        subst e63_1
        rw [op_c1 hm63]
        show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)) v1) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) v1)
        have hn64 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)) v1) (node (node (node (node p1318 p1318) p1319) p1318) p1320) := by
          intro h
          obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)) v1) (node (node (node (node p1318 p1318) p1319) p1318) p1320) := by
          intro h
          obtain ⟨p1336, p1337, p1338, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn64 hn65]
        show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)) v1) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) v1)
        have hy66 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)) v1) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) v1 := c1_intro v1 (node v2 (node v2 v3)) (node (node (node (node p1318 p1318) p1319) p1318) p1320) p1319
        rw [op_c1 hy66]
        show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319) = (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) (node (node (node (node p1318 p1318) p1319) p1318) p1320)) (node v2 (node v2 v3))) p1319)
        rfl
      · by_cases hm67 : c2 v0 (node v2 (node v2 v3))
        · obtain ⟨p1343, p1344, p1345, ea67, eb67⟩ := c2_elim hm67
          have e67_0 : (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345)) = v0 := by grind
          subst e67_0
          have e67_1 : (node v2 (node v2 v3)) = p1343 := by grind
          subst e67_1
          rw [op_c2 hm63 hm67]
          show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345)) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))) v1) p1344) v1)
          have hn68 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))) v1) p1344 := by
            intro h
            obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))) v1) p1344 := by
            intro h
            obtain ⟨p1364, p1365, p1366, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn68 hn69]
          show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345)) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))) v1) p1344) v1)
          have hy70 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))) v1) p1344) v1 := c1_intro v1 (node v2 (node v2 v3)) p1344 (node p1344 p1345)
          rw [op_c1 hy70]
          show (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345)) = (node (node (node (node (node v2 (node v2 v3)) (node v2 (node v2 v3))) p1344) (node v2 (node v2 v3))) (node p1344 p1345))
          rfl
        · rw [op_free hm63 hm67]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3)))) v1)
          have hn71 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3))) := by
            intro h
            obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3))) := by
            intro h
            obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn71 hn72]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3)))) v1)
          have hn73 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3)))) v1 := by
            intro h
            obtain ⟨p1378, p1379, p1380, p1381, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy74 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 (node v2 v3)))) v1 := c2_intro v1 v0 (node v2 (node v2 v3))
          rw [op_c2 hn73 hy74]
          show v0 = v0
          rfl

end MDLab.TermModel.Ab21d1e652d

#print axioms MDLab.TermModel.Ab21d1e652d.law
