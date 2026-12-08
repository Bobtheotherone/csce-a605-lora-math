/-!
# A term model for  x = y*(x*((((z*x)*x)*(y*y))*y))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A09282ebac4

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

/-- rule 1:  X0 * (node X1 (node (node (node (node X2 X1) X1) (node X0 X0)) X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node (l b) (node (node (node (node (l (l (l (l (r b))))) (l b)) (l b)) (node a a)) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node (node (node X2 X1) X1) (node X0 X0)) X0)) :=
  ⟨a, (l b), (l (l (l (l (r b))))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node X1 (node (node (node (node X2 X1) X1) (node X0 X0)) X0)) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0))  ->  (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) -/
def c2 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) (node (node (l (l b)) (node a a)) a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0)) :=
  ⟨a, (l (l b)), (l (l (l (l (r (l b)))))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0)) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0))  ->  (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) -/
def c3 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (l (l (r b))) (node a a)) a))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5 X6, a = X0 ∧ b = (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0)) :=
  ⟨a, (l (l (l b))), (l (l (r (l (l b))))), (l (r (l (r (l (l b)))))), (l (l (r (l b)))), (l (r (l (r (l b))))), (l (l (r b))), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 X6 : Tr) : c3 X0 (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0)) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0))  ->  (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) -/
def c4 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (node (l (l b)) (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b)))))))) (node a a)) a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0)) :=
  ⟨a, (l (l b)), (l (l (l (l (r (l b)))))), (l (r (l (r (l b))))), rfl, h⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 X0 (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0)) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) else if c3 a b then (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else if c4 a b then (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 : Tr) : v0 = (op v1 (op v0 (op (op (op (op v2 v0) v0) (op v1 v1)) v1))) := by
  by_cases hm1 : c1 v2 v0
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = v0 := by grind
    subst e1_0
    have e1_1 : v2 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (op (op p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (op v1 v1)) v1)))
    by_cases hm2 : c1 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))
    · obtain ⟨p1006, p1007, p1008, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : p1001 = v2 := by grind
      subst e2_0
      have e2_1 : p1001 = p1006 := by grind
      subst e2_1
      have e2_2 : p1001 = p1007 := by grind
      subst e2_2
      have e2_3 : p1002 = p1008 := by grind
      subst e2_3
      rw [op_c1 hm2]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (op (op p1001 (op v1 v1)) v1)))
      have hn3 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn4 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1018, p1019, p1020, p1021, p1022, p1023, p1024, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn6 : ¬ c4 v1 v1 := by
        intro h
        obtain ⟨p1025, p1026, p1027, p1028, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5 hn6]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (op (op p1001 (node v1 v1)) v1)))
      have hn7 : ¬ c1 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1029, p1030, p1031, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1035, p1036, p1037, p1038, p1039, p1040, p1041, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1042, p1043, p1044, p1045, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (op (node p1001 (node v1 v1)) v1)))
      have hn11 : ¬ c1 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1052, p1053, p1054, p1055, p1056, p1057, p1058, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1059, p1060, p1061, p1062, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)))
      have hn15 : ¬ c1 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, p1073, p1074, p1075, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c4 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)))
      have hn19 : ¬ c1 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy20 : c2 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)) := c2_intro v1 p1001 p1002
      rw [op_c2 hn19 hy20]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001))
      rfl
    · have hn21 : ¬ c2 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c3 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1089, p1090, p1091, p1092, p1093, p1094, p1095, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node (node p1090 (node (node p1091 (node p1092 p1092)) p1092)) (node (node p1093 (node p1094 p1094)) p1094)) (node (node p1090 (node (node p1091 (node p1092 p1092)) p1092)) (node (node p1093 (node p1094 p1094)) p1094)) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c4 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1099, p1100, p1101, p1102, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm2 hn21 hn22 hn23]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (op (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (op v1 v1)) v1)))
      have hn24 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1103, p1104, p1105, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1106, p1107, p1108, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1109, p1110, p1111, p1112, p1113, p1114, p1115, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c4 v1 v1 := by
        intro h
        obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn24 hn25 hn26 hn27]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (op (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn28 : ¬ c1 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn29 : ¬ c2 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c3 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1126, p1127, p1128, p1129, p1130, p1131, p1132, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c4 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn28 hn29 hn30 hn31]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn32 : ¬ c1 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c2 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1143, p1144, p1145, p1146, p1147, p1148, p1149, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn35 : ¬ c4 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1150, p1151, p1152, p1153, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn32 hn33 hn34 hn35]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn36 : ¬ c1 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1154, p1155, p1156, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn37 : ¬ c2 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1157, p1158, p1159, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn38 : ¬ c3 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1160, p1161, p1162, p1163, p1164, p1165, p1166, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c4 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1167, p1168, p1169, p1170, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn36 hn37 hn38 hn39]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn40 : ¬ c1 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1171, p1172, p1173, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c2 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1174, p1175, p1176, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm42 : c3 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1))
      · obtain ⟨p1177, p1178, p1179, p1180, p1181, p1182, p1183, ea42, eb42⟩ := c3_elim hm42
        have e42_0 : (node p1178 (node (node p1179 (node p1180 p1180)) p1180)) = p1001 := by grind
        subst e42_0
        have e42_1 : v1 = p1177 := by grind
        subst e42_1
        have e42_2 : (node (node p1002 (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) = p1181 := by grind
        subst e42_2
        have e42_3 : v2 = p1182 := by grind
        subst e42_3
        have e42_4 : (node (node p1178 (node (node p1179 (node p1180 p1180)) p1180)) (node (node p1178 (node (node p1179 (node p1180 p1180)) p1180)) (node (node (node (node p1002 (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node v2 v2)) v2))) = p1183 := by grind
        subst e42_4
        rw [op_c3 hn40 hn41 hm42]
        show (node (node p1178 (node (node p1179 (node p1180 p1180)) p1180)) (node (node (node (node p1002 (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node v2 v2)) v2)) = (node (node p1178 (node (node p1179 (node p1180 p1180)) p1180)) (node (node (node (node p1002 (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node p1178 (node (node p1179 (node p1180 p1180)) p1180))) (node v2 v2)) v2))
        rfl
      · have hy43 : c4 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)) := c4_intro v1 p1001 p1002 v2
        rw [op_c4 hn40 hn41 hm42 hy43]
        show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))
        rfl
  · by_cases hm44 : c2 v2 v0
    · obtain ⟨p1198, p1199, p1200, ea44, eb44⟩ := c2_elim hm44
      have e44_0 : (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = v0 := by grind
      subst e44_0
      have e44_1 : v2 = p1198 := by grind
      subst e44_1
      rw [op_c2 hm1 hm44]
      show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (op (op (op (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (op v1 v1)) v1)))
      have hn45 : ¬ c1 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm46 : c2 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))
      · obtain ⟨p1210, p1211, p1212, ea46, eb46⟩ := c2_elim hm46
        have e46_0 : (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) = v2 := by grind
        subst e46_0
        have e46_1 : (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) = p1210 := by grind
        subst e46_1
        have e46_2 : p1199 = p1211 := by grind
        subst e46_2
        have e46_3 : p1200 = p1212 := by grind
        subst e46_3
        rw [op_c2 hn45 hm46]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (op (op (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (op v1 v1)) v1)))
        have hn47 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1222, p1223, p1224, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1225, p1226, p1227, p1228, p1229, p1230, p1231, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49 hn50]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (op (op (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)))
        have hn51 : ¬ c1 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1) := by
          intro h
          obtain ⟨p1236, p1237, p1238, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c2 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1) := by
          intro h
          obtain ⟨p1239, p1240, p1241, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c3 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1) := by
          intro h
          obtain ⟨p1242, p1243, p1244, p1245, p1246, p1247, p1248, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c4 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1) := by
          intro h
          obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn51 hn52 hn53 hn54]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)))
        have hn55 : ¬ c1 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c2 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1256, p1257, p1258, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c3 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1259, p1260, p1261, p1262, p1263, p1264, p1265, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c4 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn55 hn56 hn57 hn58]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)))
        have hn59 : ¬ c1 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1270, p1271, p1272, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c2 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1273, p1274, p1275, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn61 : ¬ c3 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1276, p1277, p1278, p1279, p1280, p1281, p1282, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c4 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1283, p1284, p1285, p1286, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn59 hn60 hn61 hn62]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (op v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)))
        have hn63 : ¬ c1 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c2 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1290, p1291, p1292, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy65 : c3 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node v1 v1)) v1)) := c3_intro v1 p1199 (node (node p1200 p1199) p1199) p1199 p1199 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199))
        rw [op_c3 hn63 hn64 hy65]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) = (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)))) (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199))))
        rfl
      · have hn66 : ¬ c3 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1300, p1301, p1302, p1303, p1304, p1305, p1306, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node p1301 (node (node p1302 (node p1303 p1303)) p1303)) (node (node (node (node p1200 (node p1301 (node (node p1302 (node p1303 p1303)) p1303))) (node p1301 (node (node p1302 (node p1303 p1303)) p1303))) (node (node p1301 (node (node p1302 (node p1303 p1303)) p1303)) (node p1301 (node (node p1302 (node p1303 p1303)) p1303)))) (node p1301 (node (node p1302 (node p1303 p1303)) p1303)))) (node p1301 (node (node p1302 (node p1303 p1303)) p1303)) p1200
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c4 (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1313, p1314, p1315, p1316, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn45 hm46 hn66 hn67]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (op (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (op v1 v1)) v1)))
        have hn68 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1317, p1318, p1319, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1323, p1324, p1325, p1326, p1327, p1328, p1329, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn68 hn69 hn70 hn71]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (op (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn72 : ¬ c1 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1334, p1335, p1336, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c2 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1337, p1338, p1339, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c3 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1340, p1341, p1342, p1343, p1344, p1345, p1346, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c4 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1347, p1348, p1349, p1350, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn72 hn73 hn74 hn75]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (op (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn76 : ¬ c1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1351, p1352, p1353, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1354, p1355, p1356, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1357, p1358, p1359, p1360, p1361, p1362, p1363, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c4 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1364, p1365, p1366, p1367, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn76 hn77 hn78 hn79]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (op (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn80 : ¬ c1 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1368, p1369, p1370, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c2 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1371, p1372, p1373, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c3 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1374, p1375, p1376, p1377, p1378, p1379, p1380, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c4 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1381, p1382, p1383, p1384, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn80 hn81 hn82 hn83]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (op v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn84 : ¬ c1 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1388, p1389, p1390, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy86 : c3 v1 (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) (node (node (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))) (node v1 v1)) v1)) := c3_intro v1 p1199 (node (node p1200 p1199) p1199) p1199 p1199 v2 (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)))
        rw [op_c3 hn84 hn85 hy86]
        show (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2)) = (node (node p1199 (node (node (node (node p1200 p1199) p1199) (node p1199 p1199)) p1199)) (node (node p1199 (node v2 v2)) v2))
        rfl
    · by_cases hm87 : c3 v2 v0
      · obtain ⟨p1398, p1399, p1400, p1401, p1402, p1403, p1404, ea87, eb87⟩ := c3_elim hm87
        have e87_0 : (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = v0 := by grind
        subst e87_0
        have e87_1 : v2 = p1398 := by grind
        subst e87_1
        rw [op_c3 hm1 hm44 hm87]
        show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (op (op (op (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (op v1 v1)) v1)))
        have hn88 : ¬ c1 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1418, p1419, p1420, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) p1420
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c2 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node (node (node p1426 (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node p1399 (node (node p1400 (node p1401 p1401)) p1401)))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401)))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) p1426
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm90 : c3 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))
        · obtain ⟨p1433, p1434, p1435, p1436, p1437, p1438, p1439, ea90, eb90⟩ := c3_elim hm90
          have e90_0 : (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) = v2 := by grind
          subst e90_0
          have e90_1 : (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) = p1433 := by grind
          subst e90_1
          have e90_2 : p1399 = p1434 := by grind
          subst e90_2
          have e90_3 : p1400 = p1435 := by grind
          subst e90_3
          have e90_4 : p1401 = p1436 := by grind
          subst e90_4
          have e90_5 : p1402 = p1437 := by grind
          subst e90_5
          have e90_6 : p1403 = p1438 := by grind
          subst e90_6
          have e90_7 : p1404 = p1439 := by grind
          subst e90_7
          rw [op_c3 hn88 hn89 hm90]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (op (op (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (op v1 v1)) v1)))
          have hn91 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1453, p1454, p1455, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1459, p1460, p1461, p1462, p1463, p1464, p1465, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1466, p1467, p1468, p1469, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn91 hn92 hn93 hn94]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (op (op (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)))
          have hn95 : ¬ c1 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1) := by
            intro h
            obtain ⟨p1470, p1471, p1472, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c2 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1) := by
            intro h
            obtain ⟨p1473, p1474, p1475, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c3 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1) := by
            intro h
            obtain ⟨p1476, p1477, p1478, p1479, p1480, p1481, p1482, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c4 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1) := by
            intro h
            obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn95 hn96 hn97 hn98]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)))
          have hn99 : ¬ c1 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1490, p1491, p1492, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c3 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1493, p1494, p1495, p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c4 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn99 hn100 hn101 hn102]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)))
          have hn103 : ¬ c1 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c2 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1507, p1508, p1509, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn105 : ¬ c3 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1510, p1511, p1512, p1513, p1514, p1515, p1516, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c4 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1517, p1518, p1519, p1520, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn103 hn104 hn105 hn106]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (op v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)))
          have hn107 : ¬ c1 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1521, p1522, p1523, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c2 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1524, p1525, p1526, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) p1526
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy109 : c3 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node v1 v1)) v1)) := c3_intro v1 (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) p1402 p1403 p1404 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403))
          rw [op_c3 hn107 hn108 hy109]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) = (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)))) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403))))
          rfl
        · have hn110 : ¬ c4 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p1537, p1538, p1539, p1540, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node (node (node p1539 (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1403 p1403)) p1403)) p1399 p1400 p1401 (node (node p1539 (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) p1403 (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node (node (node p1539 (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1399 (node (node p1400 (node p1401 p1401)) p1401))) (node p1403 p1403)) p1403)))
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn88 hn89 hm90 hn110]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (op (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (op v1 v1)) v1)))
          have hn111 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1554, p1555, p1556, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1557, p1558, p1559, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1560, p1561, p1562, p1563, p1564, p1565, p1566, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (op (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn115 : ¬ c1 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1571, p1572, p1573, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1574, p1575, p1576, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1577, p1578, p1579, p1580, p1581, p1582, p1583, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c4 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1584, p1585, p1586, p1587, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn115 hn116 hn117 hn118]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (op (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn119 : ¬ c1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1588, p1589, p1590, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1591, p1592, p1593, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1594, p1595, p1596, p1597, p1598, p1599, p1600, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1601, p1602, p1603, p1604, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (op (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn123 : ¬ c1 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1605, p1606, p1607, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1608, p1609, p1610, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1611, p1612, p1613, p1614, p1615, p1616, p1617, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (op v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn127 : ¬ c1 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1622, p1623, p1624, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1625, p1626, p1627, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy129 : c3 v1 (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) (node (node (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))) (node v1 v1)) v1)) := c3_intro v1 (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) p1402 p1403 p1404 v2 (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)))
          rw [op_c3 hn127 hn128 hy129]
          show (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2)) = (node (node (node p1399 (node (node p1400 (node p1401 p1401)) p1401)) (node (node p1402 (node p1403 p1403)) p1403)) (node (node p1404 (node v2 v2)) v2))
          rfl
      · by_cases hm130 : c4 v2 v0
        · obtain ⟨p1635, p1636, p1637, p1638, ea130, eb130⟩ := c4_elim hm130
          have e130_0 : (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = v0 := by grind
          subst e130_0
          have e130_1 : v2 = p1635 := by grind
          subst e130_1
          rw [op_c4 hm1 hm44 hm87 hm130]
          show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (op (op (op (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (op v1 v1)) v1)))
          have hn131 : ¬ c1 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p1656, p1657, p1658, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p1659, p1660, p1661, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p1662, p1663, p1664, p1665, p1666, p1667, p1668, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p1663 (node (node p1664 (node p1665 p1665)) p1665)) (node (node (node (node p1637 (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) (node p1638 p1638)) p1638)) p1663 p1664 p1665 (node (node p1637 (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) p1638 (node (node p1663 (node (node p1664 (node p1665 p1665)) p1665)) (node (node p1663 (node (node p1664 (node p1665 p1665)) p1665)) (node (node (node (node p1637 (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) (node p1663 (node (node p1664 (node p1665 p1665)) p1665))) (node p1638 p1638)) p1638)))
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm134 : c4 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))
          · obtain ⟨p1682, p1683, p1684, p1685, ea134, eb134⟩ := c4_elim hm134
            have e134_0 : (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) = v2 := by grind
            subst e134_0
            have e134_1 : (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) = p1682 := by grind
            subst e134_1
            have e134_2 : p1636 = p1683 := by grind
            subst e134_2
            have e134_3 : p1637 = p1684 := by grind
            subst e134_3
            have e134_4 : p1638 = p1685 := by grind
            subst e134_4
            rw [op_c4 hn131 hn132 hn133 hm134]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (op (op (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (op v1 v1)) v1)))
            have hn135 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1706, p1707, p1708, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1709, p1710, p1711, p1712, p1713, p1714, p1715, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1716, p1717, p1718, p1719, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn135 hn136 hn137 hn138]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (op (op (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)))
            have hn139 : ¬ c1 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1) := by
              intro h
              obtain ⟨p1720, p1721, p1722, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c2 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1) := by
              intro h
              obtain ⟨p1723, p1724, p1725, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c3 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1) := by
              intro h
              obtain ⟨p1726, p1727, p1728, p1729, p1730, p1731, p1732, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c4 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1) := by
              intro h
              obtain ⟨p1733, p1734, p1735, p1736, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn139 hn140 hn141 hn142]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)))
            have hn143 : ¬ c1 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1737, p1738, p1739, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c2 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1740, p1741, p1742, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c3 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1743, p1744, p1745, p1746, p1747, p1748, p1749, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c4 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1750, p1751, p1752, p1753, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn143 hn144 hn145 hn146]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)))
            have hn147 : ¬ c1 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1754, p1755, p1756, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn148 : ¬ c2 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1757, p1758, p1759, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn149 : ¬ c3 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1760, p1761, p1762, p1763, p1764, p1765, p1766, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c4 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1767, p1768, p1769, p1770, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn147 hn148 hn149 hn150]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (op v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)))
            have hn151 : ¬ c1 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1771, p1772, p1773, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c2 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1774, p1775, p1776, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy153 : c3 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node v1 v1)) v1)) := c3_intro v1 p1636 (node (node p1637 p1636) p1636) p1638 (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))
            rw [op_c3 hn151 hn152 hy153]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) = (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)))) (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))))
            rfl
          · rw [op_free hn131 hn132 hn133 hm134]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (op (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (op v1 v1)) v1)))
            have hn154 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1784, p1785, p1786, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1787, p1788, p1789, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn156 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1790, p1791, p1792, p1793, p1794, p1795, p1796, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn154 hn155 hn156 hn157]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (op (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn158 : ¬ c1 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p1801, p1802, p1803, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c2 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p1804, p1805, p1806, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c3 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p1807, p1808, p1809, p1810, p1811, p1812, p1813, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c4 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p1814, p1815, p1816, p1817, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn158 hn159 hn160 hn161]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (op (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn162 : ¬ c1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1818, p1819, p1820, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c2 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1821, p1822, p1823, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c3 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1824, p1825, p1826, p1827, p1828, p1829, p1830, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c4 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1831, p1832, p1833, p1834, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn162 hn163 hn164 hn165]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (op (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn166 : ¬ c1 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1835, p1836, p1837, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c2 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1838, p1839, p1840, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c3 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1841, p1842, p1843, p1844, p1845, p1846, p1847, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c4 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn166 hn167 hn168 hn169]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (op v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn170 : ¬ c1 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1852, p1853, p1854, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c2 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1855, p1856, p1857, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy172 : c3 v1 (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) (node (node (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))) (node v1 v1)) v1)) := c3_intro v1 p1636 (node (node p1637 p1636) p1636) p1638 (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) v2 (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)))
            rw [op_c3 hn170 hn171 hy172]
            show (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2)) = (node (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638)) (node (node (node p1636 (node p1636 (node (node (node (node p1637 p1636) p1636) (node p1638 p1638)) p1638))) (node v2 v2)) v2))
            rfl
        · rw [op_free hm1 hm44 hm87 hm130]
          show v0 = (op v1 (op v0 (op (op (op (node v2 v0) v0) (op v1 v1)) v1)))
          have hn173 : ¬ c1 (node v2 v0) v0 := by
            intro h
            obtain ⟨p1865, p1866, p1867, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn174 : ¬ c2 (node v2 v0) v0 := by
            intro h
            obtain ⟨p1868, p1869, p1870, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn175 : ¬ c3 (node v2 v0) v0 := by
            intro h
            obtain ⟨p1871, p1872, p1873, p1874, p1875, p1876, p1877, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn176 : ¬ c4 (node v2 v0) v0 := by
            intro h
            obtain ⟨p1878, p1879, p1880, p1881, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn173 hn174 hn175 hn176]
          show v0 = (op v1 (op v0 (op (op (node (node v2 v0) v0) (op v1 v1)) v1)))
          have hn177 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1882, p1883, p1884, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1885, p1886, p1887, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1888, p1889, p1890, p1891, p1892, p1893, p1894, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1895, p1896, p1897, p1898, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn177 hn178 hn179 hn180]
          show v0 = (op v1 (op v0 (op (op (node (node v2 v0) v0) (node v1 v1)) v1)))
          have hn181 : ¬ c1 (node (node v2 v0) v0) (node v1 v1) := by
            intro h
            obtain ⟨p1899, p1900, p1901, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c2 (node (node v2 v0) v0) (node v1 v1) := by
            intro h
            obtain ⟨p1902, p1903, p1904, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn183 : ¬ c3 (node (node v2 v0) v0) (node v1 v1) := by
            intro h
            obtain ⟨p1905, p1906, p1907, p1908, p1909, p1910, p1911, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn184 : ¬ c4 (node (node v2 v0) v0) (node v1 v1) := by
            intro h
            obtain ⟨p1912, p1913, p1914, p1915, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn181 hn182 hn183 hn184]
          show v0 = (op v1 (op v0 (op (node (node (node v2 v0) v0) (node v1 v1)) v1)))
          have hn185 : ¬ c1 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1916, p1917, p1918, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn186 : ¬ c2 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1919, p1920, p1921, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn187 : ¬ c3 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1922, p1923, p1924, p1925, p1926, p1927, p1928, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn188 : ¬ c4 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1929, p1930, p1931, p1932, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn185 hn186 hn187 hn188]
          show v0 = (op v1 (op v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)))
          have hn189 : ¬ c1 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1933, p1934, p1935, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn190 : ¬ c2 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1936, p1937, p1938, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c3 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1939, p1940, p1941, p1942, p1943, p1944, p1945, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn192 : ¬ c4 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1946, p1947, p1948, p1949, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn189 hn190 hn191 hn192]
          show v0 = (op v1 (node v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)))
          have hy193 : c1 v1 (node v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)) := c1_intro v1 v0 v2
          rw [op_c1 hy193]
          show v0 = v0
          rfl

end MDLab.TermModel.A09282ebac4

#print axioms MDLab.TermModel.A09282ebac4.law
