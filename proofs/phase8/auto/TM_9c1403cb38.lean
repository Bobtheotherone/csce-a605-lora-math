/-!
# A term model for  x = (y*(z*y))*(x*(((x*x)*z)*z))  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A9c1403cb38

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

/-- rule 1:  (node X0 (node X1 X0)) * (node X2 (node (node (node X2 X2) X1) X1))  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l a))) ∧ b = (node (l b) (node (node (node (l b) (l b)) (l (r a))) (l (r a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node X1 X0)) ∧ b = (node X2 (node (node (node X2 X2) X1) X1)) :=
  ⟨(l a), (l (r a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node X1 X0)) (node X2 (node (node (node X2 X2) X1) X1)) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node (node (node X0 X0) X1) X1)) X0) * (node X2 (node (node (node X2 X2) X3) X3))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (node (l (l a)) (l (l a))) (r (l (r (l a))))) (r (l (r (l a)))))) (l (l a))) ∧ b = (node (l b) (node (node (node (l b) (l b)) (r (l (r b)))) (r (l (r b)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node (node (node X0 X0) X1) X1)) X0) ∧ b = (node X2 (node (node (node X2 X2) X3) X3)) :=
  ⟨(l (l a)), (r (l (r (l a)))), (l b), (r (l (r b))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node X0 (node (node (node X0 X0) X1) X1)) X0) (node X2 (node (node (node X2 X2) X3) X3)) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 (op v2 v1)) (op v0 (op (op (op v0 v0) v2) v2))) := by
  by_cases hm1 : c1 v2 v1
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1002 (node (node (node p1002 p1002) p1001) p1001)) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1000 (node p1001 p1000)) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (op v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn2 : ¬ c1 (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002 := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002 := by
      intro h
      obtain ⟨p1009, p1010, p1011, p1012, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (op v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn4 : ¬ c1 v0 v0 := by
      intro h
      obtain ⟨p1013, p1014, p1015, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c2 v0 v0 := by
      intro h
      obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn4 hn5]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn6 : ¬ c1 (node v0 v0) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node v0 v0) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn8 : ¬ c1 (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn10 : ¬ c1 v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000))) := by
      intro h
      obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000))) := by
      intro h
      obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn12 : ¬ c1 (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))) := by
      intro h
      obtain ⟨p1041, p1042, p1043, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy13 : c2 (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))) := c2_intro p1002 p1001 v0 (node p1000 (node p1001 p1000))
    rw [op_c2 hn12 hy13]
    show v0 = v0
    rfl
  · by_cases hm14 : c2 v2 v1
    · obtain ⟨p1048, p1049, p1050, p1051, ea14, eb14⟩ := c2_elim hm14
      have e14_0 : (node p1050 (node (node (node p1050 p1050) p1051) p1051)) = v1 := by grind
      subst e14_0
      have e14_1 : (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048) = v2 := by grind
      subst e14_1
      rw [op_c2 hm1 hm14]
      show v0 = (op (op (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (op v0 (op (op (op v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn15 : ¬ c1 (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050 := by
        intro h
        obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050 := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16]
      show v0 = (op (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (op v0 (op (op (op v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn17 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn17 hn18]
      show v0 = (op (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (op v0 (op (op (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn19 : ¬ c1 (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048) := by
        intro h
        obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20]
      show v0 = (op (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (op v0 (op (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn21 : ¬ c1 (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048) := by
        intro h
        obtain ⟨p1083, p1084, p1085, p1086, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22]
      show v0 = (op (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (op v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn23 : ¬ c1 v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) := by
        intro h
        obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) := by
        intro h
        obtain ⟨p1090, p1091, p1092, p1093, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24]
      show v0 = (op (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (node v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))))
      have hn25 : ¬ c1 (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (node v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))) := by
        intro h
        obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy26 : c2 (node (node p1050 (node (node (node p1050 p1050) p1051) p1051)) p1050) (node v0 (node (node (node v0 v0) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)) (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048))) := c2_intro p1050 p1051 v0 (node (node p1048 (node (node (node p1048 p1048) p1049) p1049)) p1048)
      rw [op_c2 hn25 hy26]
      show v0 = v0
      rfl
    · rw [op_free hm1 hm14]
      show v0 = (op (op v1 (node v2 v1)) (op v0 (op (op (op v0 v0) v2) v2)))
      have hn27 : ¬ c1 v1 (node v2 v1) := by
        intro h
        obtain ⟨p1101, p1102, p1103, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c2 v1 (node v2 v1) := by
        intro h
        obtain ⟨p1104, p1105, p1106, p1107, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn27 hn28]
      show v0 = (op (node v1 (node v2 v1)) (op v0 (op (op (op v0 v0) v2) v2)))
      have hn29 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1108, p1109, p1110, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn29 hn30]
      show v0 = (op (node v1 (node v2 v1)) (op v0 (op (op (node v0 v0) v2) v2)))
      have hn31 : ¬ c1 (node v0 v0) v2 := by
        intro h
        obtain ⟨p1115, p1116, p1117, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn32 : ¬ c2 (node v0 v0) v2 := by
        intro h
        obtain ⟨p1118, p1119, p1120, p1121, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn31 hn32]
      show v0 = (op (node v1 (node v2 v1)) (op v0 (op (node (node v0 v0) v2) v2)))
      have hn33 : ¬ c1 (node (node v0 v0) v2) v2 := by
        intro h
        obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c2 (node (node v0 v0) v2) v2 := by
        intro h
        obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn33 hn34]
      show v0 = (op (node v1 (node v2 v1)) (op v0 (node (node (node v0 v0) v2) v2)))
      have hn35 : ¬ c1 v0 (node (node (node v0 v0) v2) v2) := by
        intro h
        obtain ⟨p1129, p1130, p1131, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn36 : ¬ c2 v0 (node (node (node v0 v0) v2) v2) := by
        intro h
        obtain ⟨p1132, p1133, p1134, p1135, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn35 hn36]
      show v0 = (op (node v1 (node v2 v1)) (node v0 (node (node (node v0 v0) v2) v2)))
      have hy37 : c1 (node v1 (node v2 v1)) (node v0 (node (node (node v0 v0) v2) v2)) := c1_intro v1 v2 v0
      rw [op_c1 hy37]
      show v0 = v0
      rfl

end MDLab.TermModel.A9c1403cb38

#print axioms MDLab.TermModel.A9c1403cb38.law
