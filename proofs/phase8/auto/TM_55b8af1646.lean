/-!
# A term model for  x = (((y*y)*x)*((y*y)*(x*(z*x))))*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A55b8af1646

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

/-- rule 1:  (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (node (l (l (l a))) (l (l (l a)))) (node (r (l a)) (r (r (r a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (r (r (r a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) * X0  ->  (node (node (node X1 X1) X2) (node (node X1 X1) X3)) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a))))))) (node (node (l (l (l a))) (l (l (l a)))) (r (l (r (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r (r (r (l a)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0 := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a)))))) := by
  simp [op, h1, h2]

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
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (node v1 v1) v0) (op (node v1 v1) (op v0 (op v2 v0)))) v1)
  have hn3 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (op v2 v0)))) v1)
  by_cases hm5 : c1 v2 v0
  · obtain ⟨p1014, p1015, p1016, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node (node v0 v0) p1015) (node (node v0 v0) (node p1015 p1016))) = v2 := by grind
    subst e5_0
    have e5_1 : v0 = p1014 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 p1015))) v1)
    by_cases hm6 : c1 v0 p1015
    · obtain ⟨p1020, p1021, p1022, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022))) = v0 := by grind
      subst e6_0
      have e6_1 : p1015 = p1020 := by grind
      subst e6_1
      rw [op_c1 hm6]
      show (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022))) = (op (op (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (op (node v1 v1) p1021)) v1)
      have hn7 : ¬ c1 (node v1 v1) p1021 := by
        intro h
        obtain ⟨p1026, p1027, p1028, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 (node v1 v1) p1021 := by
        intro h
        obtain ⟨p1029, p1030, p1031, p1032, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8]
      show (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022))) = (op (op (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021)) v1)
      have hn9 : ¬ c1 (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021) := by
        intro h
        obtain ⟨p1033, p1034, p1035, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c2 (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn9 hn10]
      show (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022))) = (op (node (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021)) v1)
      have hn11 : ¬ c1 (node (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021)) v1 := by
        intro h
        obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy12 : c2 (node (node (node v1 v1) (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))) (node (node v1 v1) p1021)) v1 := c2_intro v1 p1015 p1021 (node p1021 p1022)
      rw [op_c2 hn11 hy12]
      show (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022))) = (node (node (node p1015 p1015) p1021) (node (node p1015 p1015) (node p1021 p1022)))
      rfl
    · by_cases hm13 : c2 v0 p1015
      · obtain ⟨p1047, p1048, p1049, p1050, ea13, eb13⟩ := c2_elim hm13
        have e13_0 : (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049)) = v0 := by grind
        subst e13_0
        have e13_1 : p1015 = p1047 := by grind
        subst e13_1
        rw [op_c2 hm6 hm13]
        show (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049)) = (op (op (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (op (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)))) v1)
        have hn14 : ¬ c1 (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)) := by
          intro h
          obtain ⟨p1058, p1059, p1060, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn15 : ¬ c2 (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)) := by
          intro h
          obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn14 hn15]
        show (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049)) = (op (op (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)))) v1)
        have hn16 : ¬ c1 (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) := by
          intro h
          obtain ⟨p1065, p1066, p1067, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) := by
          intro h
          obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17]
        show (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049)) = (op (node (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)))) v1)
        have hn18 : ¬ c1 (node (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)))) v1 := by
          intro h
          obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy19 : c2 (node (node (node v1 v1) (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))) (node (node v1 v1) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)))) v1 := c2_intro v1 p1015 (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050)) p1049
        rw [op_c2 hn18 hy19]
        show (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049)) = (node (node (node p1015 p1015) (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1050))) (node (node p1015 p1015) p1049))
        rfl
      · rw [op_free hm6 hm13]
        show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 p1015))) v1)
        have hn20 : ¬ c1 (node v1 v1) (node v0 p1015) := by
          intro h
          obtain ⟨p1079, p1080, p1081, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c2 (node v1 v1) (node v0 p1015) := by
          intro h
          obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn20 hn21]
        show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1015))) v1)
        have hn22 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1015)) := by
          intro h
          obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1015)) := by
          intro h
          obtain ⟨p1089, p1090, p1091, p1092, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23]
        show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1015))) v1)
        have hy24 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1015))) v1 := c1_intro v1 v0 p1015
        rw [op_c1 hy24]
        show v0 = v0
        rfl
  · by_cases hm25 : c2 v2 v0
    · obtain ⟨p1096, p1097, p1098, p1099, ea25, eb25⟩ := c2_elim hm25
      have e25_0 : (node (node (node v0 v0) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node v0 v0) p1098)) = v2 := by grind
      subst e25_0
      have e25_1 : v0 = p1096 := by grind
      subst e25_1
      rw [op_c2 hm5 hm25]
      show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))))) v1)
      by_cases hm26 : c1 v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))
      · obtain ⟨p1107, p1108, p1109, ea26, eb26⟩ := c1_elim hm26
        have e26_0 : (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109))) = v0 := by grind
        subst e26_0
        have e26_1 : (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) = p1107 := by grind
        subst e26_1
        rw [op_c1 hm26]
        show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (op (node v1 v1) p1108)) v1)
        have hn27 : ¬ c1 (node v1 v1) p1108 := by
          intro h
          obtain ⟨p1116, p1117, p1118, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c2 (node v1 v1) p1108 := by
          intro h
          obtain ⟨p1119, p1120, p1121, p1122, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn27 hn28]
        show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109))) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108)) v1)
        have hn29 : ¬ c1 (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108) := by
          intro h
          obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c2 (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108) := by
          intro h
          obtain ⟨p1126, p1127, p1128, p1129, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn29 hn30]
        show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109))) = (op (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108)) v1)
        have hn31 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108)) v1 := by
          intro h
          obtain ⟨p1130, p1131, p1132, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy32 : c2 (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))) (node (node v1 v1) p1108)) v1 := c2_intro v1 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) p1108 (node p1108 p1109)
        rw [op_c2 hn31 hy32]
        show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109))) = (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1108) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node p1108 p1109)))
        rfl
      · by_cases hm33 : c2 v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))
        · obtain ⟨p1137, p1138, p1139, p1140, ea33, eb33⟩ := c2_elim hm33
          have e33_0 : (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139)) = v0 := by grind
          subst e33_0
          have e33_1 : (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) = p1137 := by grind
          subst e33_1
          rw [op_c2 hm26 hm33]
          show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139)) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (op (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)))) v1)
          have hn34 : ¬ c1 (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)) := by
            intro h
            obtain ⟨p1151, p1152, p1153, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c2 (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)) := by
            intro h
            obtain ⟨p1154, p1155, p1156, p1157, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn34 hn35]
          show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139)) = (op (op (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)))) v1)
          have hn36 : ¬ c1 (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) := by
            intro h
            obtain ⟨p1158, p1159, p1160, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c2 (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) := by
            intro h
            obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn36 hn37]
          show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139)) = (op (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)))) v1)
          have hn38 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)))) v1 := by
            intro h
            obtain ⟨p1165, p1166, p1167, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy39 : c2 (node (node (node v1 v1) (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))) (node (node v1 v1) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)))) v1 := c2_intro v1 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140)) p1139
          rw [op_c2 hn38 hy39]
          show (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139)) = (node (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1140))) (node (node (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)) (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) p1139))
          rfl
        · rw [op_free hm26 hm33]
          show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))))) v1)
          have hn40 : ¬ c1 (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) := by
            intro h
            obtain ⟨p1172, p1173, p1174, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn41 : ¬ c2 (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))) := by
            intro h
            obtain ⟨p1175, p1176, p1177, p1178, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn40 hn41]
          show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))))) v1)
          have hn42 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)))) := by
            intro h
            obtain ⟨p1179, p1180, p1181, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099)))) := by
            intro h
            obtain ⟨p1182, p1183, p1184, p1185, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn42 hn43]
          show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))))) v1)
          have hy44 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))))) v1 := c1_intro v1 v0 (node (node (node p1097 p1097) p1098) (node (node p1097 p1097) p1099))
          rw [op_c1 hy44]
          show v0 = v0
          rfl
    · rw [op_free hm5 hm25]
      show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (op v0 (node v2 v0)))) v1)
      have hn45 : ¬ c1 v0 (node v2 v0) := by
        intro h
        obtain ⟨p1189, p1190, p1191, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c2 v0 (node v2 v0) := by
        intro h
        obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn45 hn46]
      show v0 = (op (op (node (node v1 v1) v0) (op (node v1 v1) (node v0 (node v2 v0)))) v1)
      have hn47 : ¬ c1 (node v1 v1) (node v0 (node v2 v0)) := by
        intro h
        obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c2 (node v1 v1) (node v0 (node v2 v0)) := by
        intro h
        obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn47 hn48]
      show v0 = (op (op (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1)
      have hn49 : ¬ c1 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
        intro h
        obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c2 (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
        intro h
        obtain ⟨p1206, p1207, p1208, p1209, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn49 hn50]
      show v0 = (op (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1)
      have hy51 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node v2 v0)))) v1 := c1_intro v1 v0 (node v2 v0)
      rw [op_c1 hy51]
      show v0 = v0
      rfl

end MDLab.TermModel.A55b8af1646

#print axioms MDLab.TermModel.A55b8af1646.law
