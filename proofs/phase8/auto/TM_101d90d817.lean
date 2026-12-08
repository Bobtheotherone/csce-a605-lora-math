/-!
# A term model for  x = y*(x*((((z*x)*x)*(y*y))*y))  (6 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A101d90d817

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

/-- rule 2:  X0 * (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0))  ->  (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) -/
def c2 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (node (l (l b)) (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b)))))))) (node a a)) a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0)) :=
  ⟨a, (l (l b)), (l (l (l (l (r (l b)))))), (l (r (l (r (l b))))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 X0 (node (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3)) (node (node (node X1 (node X1 (node (node (node (node X2 X1) X1) (node X3 X3)) X3))) (node X0 X0)) X0)) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0))  ->  (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) -/
def c3 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) (node (node (l (l b)) (node a a)) a))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0)) :=
  ⟨a, (l (l b)), (l (l (l (l (r (l b)))))), rfl, h⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 X0 (node (node X1 (node (node (node (node X2 X1) X1) (node X1 X1)) X1)) (node (node X1 (node X0 X0)) X0)) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 (node (node (node X7 X8) (node X9 X3)) X10)) (node X0 X0)) X0))  ->  (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) -/
def c4 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (node (l (l (l (r b)))) (node (node (node (l (l (l (r (l (l (r b))))))) (r (l (l (r (l (l (r b)))))))) (node (l (r (l (r (l (l (r b))))))) (l (r (l (r (l (l b)))))))) (r (r (l (l (r b))))))) (node a a)) a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10, a = X0 ∧ b = (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 (node (node (node X7 X8) (node X9 X3)) X10)) (node X0 X0)) X0)) :=
  ⟨a, (l (l (l b))), (l (l (r (l (l b))))), (l (r (l (r (l (l b)))))), (l (l (r (l b)))), (l (r (l (r (l b))))), (l (l (l (r b)))), (l (l (l (r (l (l (r b))))))), (r (l (l (r (l (l (r b))))))), (l (r (l (r (l (l (r b))))))), (r (r (l (l (r b))))), rfl, h⟩

theorem c4_intro (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : Tr) : c4 X0 (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 (node (node (node X7 X8) (node X9 X3)) X10)) (node X0 X0)) X0)) := by
  simp [c4, l, r]

/-- rule 5:  X0 * (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 X7) (node X0 X0)) X0))  ->  (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) -/
def c5 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (node (l (l (l (r b)))) (r (l (l (r b))))) (node a a)) a))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4 X5 X6 X7, a = X0 ∧ b = (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 X7) (node X0 X0)) X0)) :=
  ⟨a, (l (l (l b))), (l (l (r (l (l b))))), (l (r (l (r (l (l b)))))), (l (l (r (l b)))), (l (r (l (r (l b))))), (l (l (l (r b)))), (r (l (l (r b)))), rfl, h⟩

theorem c5_intro (X0 X1 X2 X3 X4 X5 X6 X7 : Tr) : c5 X0 (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node (node X6 X7) (node X0 X0)) X0)) := by
  simp [c5, l, r]

/-- rule 6:  X0 * (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0))  ->  (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) -/
def c6 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (l (l (r b))) (node a a)) a))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2 X3 X4 X5 X6, a = X0 ∧ b = (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0)) :=
  ⟨a, (l (l (l b))), (l (l (r (l (l b))))), (l (r (l (r (l (l b)))))), (l (l (r (l b)))), (l (r (l (r (l b))))), (l (l (r b))), rfl, h⟩

theorem c6_intro (X0 X1 X2 X3 X4 X5 X6 : Tr) : c6 X0 (node (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X4 (node X5 X5)) X5)) (node (node X6 (node X0 X0)) X0)) := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else if c3 a b then (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) else if c4 a b then (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else if c5 a b then (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else if c6 a b then (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (l (l b)) (node (node (node (node (l (l (l (l (r (l b)))))) (l (l b))) (l (l b))) (node (l (l b)) (l (l b)))) (l (l b)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (node (node (l (l (l b))) (node (node (l (l (r (l (l b))))) (node (l (r (l (r (l (l b)))))) (l (r (l (r (l (l b)))))))) (l (r (l (r (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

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
        obtain ⟨p1015, p1016, p1017, p1018, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn6 : ¬ c4 v1 v1 := by
        intro h
        obtain ⟨p1022, p1023, p1024, p1025, p1026, p1027, p1028, p1029, p1030, p1031, p1032, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn7 : ¬ c5 v1 v1 := by
        intro h
        obtain ⟨p1033, p1034, p1035, p1036, p1037, p1038, p1039, p1040, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c6 v1 v1 := by
        intro h
        obtain ⟨p1041, p1042, p1043, p1044, p1045, p1046, p1047, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5 hn6 hn7 hn8]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (op (op p1001 (node v1 v1)) v1)))
      have hn9 : ¬ c1 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c2 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1051, p1052, p1053, p1054, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c3 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c4 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1058, p1059, p1060, p1061, p1062, p1063, p1064, p1065, p1066, p1067, p1068, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c5 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, p1073, p1074, p1075, p1076, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c6 p1001 (node v1 v1) := by
        intro h
        obtain ⟨p1077, p1078, p1079, p1080, p1081, p1082, p1083, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn9 hn10 hn11 hn12 hn13 hn14]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (op (node p1001 (node v1 v1)) v1)))
      have hn15 : ¬ c1 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1084, p1085, p1086, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1087, p1088, p1089, p1090, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c4 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1094, p1095, p1096, p1097, p1098, p1099, p1100, p1101, p1102, p1103, p1104, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c5 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1105, p1106, p1107, p1108, p1109, p1110, p1111, p1112, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c6 (node p1001 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1113, p1114, p1115, p1116, p1117, p1118, p1119, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16 hn17 hn18 hn19 hn20]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)))
      have hn21 : ¬ c1 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1123, p1124, p1125, p1126, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c3 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1127, p1128, p1129, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c4 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1130, p1131, p1132, p1133, p1134, p1135, p1136, p1137, p1138, p1139, p1140, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c5 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1141, p1142, p1143, p1144, p1145, p1146, p1147, p1148, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c6 (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1149, p1150, p1151, p1152, p1153, p1154, p1155, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22 hn23 hn24 hn25 hn26]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (op v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)))
      have hn27 : ¬ c1 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c2 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy29 : c3 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) (node (node p1001 (node v1 v1)) v1)) := c3_intro v1 p1001 p1002
      rw [op_c3 hn27 hn28 hy29]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001)) = (node p1001 (node (node (node (node p1002 p1001) p1001) (node p1001 p1001)) p1001))
      rfl
    · have hn30 : ¬ c2 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c3 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn32 : ¬ c4 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1173, p1174, p1175, p1176, p1177, p1178, p1179, p1180, p1181, p1182, p1183, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node (node (node p1180 p1181) (node (node p1175 (node p1176 p1176)) p1176)) (node (node p1177 (node p1178 p1178)) p1178)) (node (node (node p1180 p1181) (node (node p1175 (node p1176 p1176)) p1176)) (node (node p1177 (node p1178 p1178)) p1178)) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c5 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1187, p1188, p1189, p1190, p1191, p1192, p1193, p1194, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node (node p1188 (node (node p1189 (node p1190 p1190)) p1190)) (node (node p1191 (node p1192 p1192)) p1192)) (node (node p1188 (node (node p1189 (node p1190 p1190)) p1190)) (node (node p1191 (node p1192 p1192)) p1192)) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c6 p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1198, p1199, p1200, p1201, p1202, p1203, p1204, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node (node p1199 (node (node p1200 (node p1201 p1201)) p1201)) (node (node p1202 (node p1203 p1203)) p1203)) (node (node p1199 (node (node p1200 (node p1201 p1201)) p1201)) (node (node p1202 (node p1203 p1203)) p1203)) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm2 hn30 hn31 hn32 hn33 hn34]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (op (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (op v1 v1)) v1)))
      have hn35 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1208, p1209, p1210, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn36 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1211, p1212, p1213, p1214, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn37 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn38 : ¬ c4 v1 v1 := by
        intro h
        obtain ⟨p1218, p1219, p1220, p1221, p1222, p1223, p1224, p1225, p1226, p1227, p1228, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c5 v1 v1 := by
        intro h
        obtain ⟨p1229, p1230, p1231, p1232, p1233, p1234, p1235, p1236, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c6 v1 v1 := by
        intro h
        obtain ⟨p1237, p1238, p1239, p1240, p1241, p1242, p1243, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn35 hn36 hn37 hn38 hn39 hn40]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (op (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn41 : ¬ c1 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1244, p1245, p1246, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c2 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c3 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1251, p1252, p1253, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c4 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1254, p1255, p1256, p1257, p1258, p1259, p1260, p1261, p1262, p1263, p1264, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c5 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1265, p1266, p1267, p1268, p1269, p1270, p1271, p1272, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c6 (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1) := by
        intro h
        obtain ⟨p1273, p1274, p1275, p1276, p1277, p1278, p1279, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn41 hn42 hn43 hn44 hn45 hn46]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (op (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn47 : ¬ c1 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c2 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1283, p1284, p1285, p1286, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c3 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c4 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1290, p1291, p1292, p1293, p1294, p1295, p1296, p1297, p1298, p1299, p1300, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c5 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1301, p1302, p1303, p1304, p1305, p1306, p1307, p1308, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c6 (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1309, p1310, p1311, p1312, p1313, p1314, p1315, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn47 hn48 hn49 hn50 hn51 hn52]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (op (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn53 : ¬ c1 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c2 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c3 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn56 : ¬ c4 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1326, p1327, p1328, p1329, p1330, p1331, p1332, p1333, p1334, p1335, p1336, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c5 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1337, p1338, p1339, p1340, p1341, p1342, p1343, p1344, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c6 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1345, p1346, p1347, p1348, p1349, p1350, p1351, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn53 hn54 hn55 hn56 hn57 hn58]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (op v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)))
      have hn59 : ¬ c1 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1352, p1353, p1354, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy60 : c2 v1 (node (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) (node (node (node p1001 (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))) (node v1 v1)) v1)) := c2_intro v1 p1001 p1002 v2
      rw [op_c2 hn59 hy60]
      show (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2)) = (node p1001 (node (node (node (node p1002 p1001) p1001) (node v2 v2)) v2))
      rfl
  · by_cases hm61 : c2 v2 v0
    · obtain ⟨p1359, p1360, p1361, p1362, ea61, eb61⟩ := c2_elim hm61
      have e61_0 : (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = v0 := by grind
      subst e61_0
      have e61_1 : v2 = p1359 := by grind
      subst e61_1
      rw [op_c2 hm1 hm61]
      show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (op (op (op (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (op v1 v1)) v1)))
      have hn62 : ¬ c1 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) := by
        intro h
        obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm63 : c2 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))
      · obtain ⟨p1373, p1374, p1375, p1376, ea63, eb63⟩ := c2_elim hm63
        have e63_0 : (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) = v2 := by grind
        subst e63_0
        have e63_1 : (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) = p1373 := by grind
        subst e63_1
        have e63_2 : p1360 = p1374 := by grind
        subst e63_2
        have e63_3 : p1361 = p1375 := by grind
        subst e63_3
        have e63_4 : p1362 = p1376 := by grind
        subst e63_4
        rw [op_c2 hn62 hm63]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (op (op (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (op v1 v1)) v1)))
        have hn64 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1384, p1385, p1386, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1387, p1388, p1389, p1390, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1391, p1392, p1393, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1394, p1395, p1396, p1397, p1398, p1399, p1400, p1401, p1402, p1403, p1404, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c5 v1 v1 := by
          intro h
          obtain ⟨p1405, p1406, p1407, p1408, p1409, p1410, p1411, p1412, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c6 v1 v1 := by
          intro h
          obtain ⟨p1413, p1414, p1415, p1416, p1417, p1418, p1419, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn64 hn65 hn66 hn67 hn68 hn69]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (op (op (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)))
        have hn70 : ¬ c1 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c2 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1423, p1424, p1425, p1426, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c3 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c4 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1430, p1431, p1432, p1433, p1434, p1435, p1436, p1437, p1438, p1439, p1440, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c5 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1441, p1442, p1443, p1444, p1445, p1446, p1447, p1448, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c6 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1) := by
          intro h
          obtain ⟨p1449, p1450, p1451, p1452, p1453, p1454, p1455, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn70 hn71 hn72 hn73 hn74 hn75]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)))
        have hn76 : ¬ c1 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1459, p1460, p1461, p1462, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1463, p1464, p1465, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c4 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1466, p1467, p1468, p1469, p1470, p1471, p1472, p1473, p1474, p1475, p1476, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c5 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1477, p1478, p1479, p1480, p1481, p1482, p1483, p1484, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c6 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1485, p1486, p1487, p1488, p1489, p1490, p1491, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn76 hn77 hn78 hn79 hn80 hn81]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)))
        have hn82 : ¬ c1 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1492, p1493, p1494, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c2 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1495, p1496, p1497, p1498, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c3 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c4 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1502, p1503, p1504, p1505, p1506, p1507, p1508, p1509, p1510, p1511, p1512, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c5 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1513, p1514, p1515, p1516, p1517, p1518, p1519, p1520, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c6 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1521, p1522, p1523, p1524, p1525, p1526, p1527, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn82 hn83 hn84 hn85 hn86 hn87]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (op v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)))
        have hn88 : ¬ c1 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1528, p1529, p1530, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c2 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1531, p1532, p1533, p1534, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c3 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1535, p1536, p1537, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy91 : c4 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node v1 v1)) v1)) := c4_intro v1 p1360 (node (node p1361 p1360) p1360) p1362 (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) p1360 (node p1361 p1360) p1360 p1362 p1362
        rw [op_c4 hn88 hn89 hn90 hy91]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) = (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)))) (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))))
        rfl
      · have hn92 : ¬ c3 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1549, p1550, p1551, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c4 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1552, p1553, p1554, p1555, p1556, p1557, p1558, p1559, p1560, p1561, p1562, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node (node p1559 p1560) (node (node p1554 (node p1555 p1555)) p1555)) (node (node (node (node p1361 (node (node p1559 p1560) (node (node p1554 (node p1555 p1555)) p1555))) (node (node p1559 p1560) (node (node p1554 (node p1555 p1555)) p1555))) (node p1362 p1362)) p1362)) (node (node p1559 p1560) (node (node p1554 (node p1555 p1555)) p1555)) p1361 p1362
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c5 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1570, p1571, p1572, p1573, p1574, p1575, p1576, p1577, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node p1571 (node (node p1572 (node p1573 p1573)) p1573)) (node (node (node (node p1361 (node p1571 (node (node p1572 (node p1573 p1573)) p1573))) (node p1571 (node (node p1572 (node p1573 p1573)) p1573))) (node p1362 p1362)) p1362)) (node p1571 (node (node p1572 (node p1573 p1573)) p1573)) p1361 p1362
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c6 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1585, p1586, p1587, p1588, p1589, p1590, p1591, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node p1586 (node (node p1587 (node p1588 p1588)) p1588)) (node (node (node (node p1361 (node p1586 (node (node p1587 (node p1588 p1588)) p1588))) (node p1586 (node (node p1587 (node p1588 p1588)) p1588))) (node p1362 p1362)) p1362)) (node p1586 (node (node p1587 (node p1588 p1588)) p1588)) p1361 p1362
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn62 hm63 hn92 hn93 hn94 hn95]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (op (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (op v1 v1)) v1)))
        have hn96 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1599, p1600, p1601, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1602, p1603, p1604, p1605, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1606, p1607, p1608, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1609, p1610, p1611, p1612, p1613, p1614, p1615, p1616, p1617, p1618, p1619, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c5 v1 v1 := by
          intro h
          obtain ⟨p1620, p1621, p1622, p1623, p1624, p1625, p1626, p1627, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c6 v1 v1 := by
          intro h
          obtain ⟨p1628, p1629, p1630, p1631, p1632, p1633, p1634, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn96 hn97 hn98 hn99 hn100 hn101]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (op (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn102 : ¬ c1 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1635, p1636, p1637, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c2 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1638, p1639, p1640, p1641, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn104 : ¬ c3 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1642, p1643, p1644, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn105 : ¬ c4 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1645, p1646, p1647, p1648, p1649, p1650, p1651, p1652, p1653, p1654, p1655, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c5 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1656, p1657, p1658, p1659, p1660, p1661, p1662, p1663, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c6 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1664, p1665, p1666, p1667, p1668, p1669, p1670, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn102 hn103 hn104 hn105 hn106 hn107]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (op (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn108 : ¬ c1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn109 : ¬ c2 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1674, p1675, p1676, p1677, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn110 : ¬ c3 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1678, p1679, p1680, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn111 : ¬ c4 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1681, p1682, p1683, p1684, p1685, p1686, p1687, p1688, p1689, p1690, p1691, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn112 : ¬ c5 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1692, p1693, p1694, p1695, p1696, p1697, p1698, p1699, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn113 : ¬ c6 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1700, p1701, p1702, p1703, p1704, p1705, p1706, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn108 hn109 hn110 hn111 hn112 hn113]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (op (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn114 : ¬ c1 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1707, p1708, p1709, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn115 : ¬ c2 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1710, p1711, p1712, p1713, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn116 : ¬ c3 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1714, p1715, p1716, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn117 : ¬ c4 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1717, p1718, p1719, p1720, p1721, p1722, p1723, p1724, p1725, p1726, p1727, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn118 : ¬ c5 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1728, p1729, p1730, p1731, p1732, p1733, p1734, p1735, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn119 : ¬ c6 (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1736, p1737, p1738, p1739, p1740, p1741, p1742, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn114 hn115 hn116 hn117 hn118 hn119]
        show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (op v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)))
        have hn120 : ¬ c1 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1743, p1744, p1745, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn121 : ¬ c2 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1746, p1747, p1748, p1749, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn122 : ¬ c3 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1750, p1751, p1752, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm123 : c4 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1))
        · obtain ⟨p1753, p1754, p1755, p1756, p1757, p1758, p1759, p1760, p1761, p1762, p1763, ea123, eb123⟩ := c4_elim hm123
          have e123_0 : (node p1760 p1761) = p1360 := by grind
          subst e123_0
          have e123_1 : v1 = p1753 := by grind
          subst e123_1
          have e123_2 : (node p1760 p1761) = p1754 := by grind
          subst e123_2
          have e123_3 : (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) = p1755 := by grind
          subst e123_3
          have e123_4 : p1362 = p1756 := by grind
          subst e123_4
          have e123_5 : (node (node p1760 p1761) (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362))) = p1757 := by grind
          subst e123_5
          have e123_6 : v2 = p1758 := by grind
          subst e123_6
          have e123_7 : (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362)) = p1759 := by grind
          subst e123_7
          have e123_8 : (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) = p1762 := by grind
          subst e123_8
          have e123_9 : (node (node (node (node p1760 p1761) (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362))) (node v2 v2)) v2) = p1763 := by grind
          subst e123_9
          rw [op_c4 hn120 hn121 hn122 hm123]
          show (node (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362)) (node (node (node (node p1760 p1761) (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (node (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362)) (node (node (node (node p1760 p1761) (node (node p1760 p1761) (node (node (node (node p1361 (node p1760 p1761)) (node p1760 p1761)) (node p1362 p1362)) p1362))) (node v2 v2)) v2))
          rfl
        · have hy124 : c5 v1 (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) (node (node (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))) (node v1 v1)) v1)) := c5_intro v1 p1360 (node (node p1361 p1360) p1360) p1362 (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) v2 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))
          rw [op_c5 hn120 hn121 hn122 hm123 hy124]
          show (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2)) = (node (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362)) (node (node (node p1360 (node p1360 (node (node (node (node p1361 p1360) p1360) (node p1362 p1362)) p1362))) (node v2 v2)) v2))
          rfl
    · by_cases hm125 : c3 v2 v0
      · obtain ⟨p1790, p1791, p1792, ea125, eb125⟩ := c3_elim hm125
        have e125_0 : (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = v0 := by grind
        subst e125_0
        have e125_1 : v2 = p1790 := by grind
        subst e125_1
        rw [op_c3 hm1 hm61 hm125]
        show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (op (op (op (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (op v1 v1)) v1)))
        have hn126 : ¬ c1 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1803, p1804, p1805, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn127 : ¬ c2 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) := by
          intro h
          obtain ⟨p1806, p1807, p1808, p1809, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm128 : c3 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))
        · obtain ⟨p1810, p1811, p1812, ea128, eb128⟩ := c3_elim hm128
          have e128_0 : (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) = v2 := by grind
          subst e128_0
          have e128_1 : (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) = p1810 := by grind
          subst e128_1
          have e128_2 : p1791 = p1811 := by grind
          subst e128_2
          have e128_3 : p1792 = p1812 := by grind
          subst e128_3
          rw [op_c3 hn126 hn127 hm128]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (op (op (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (op v1 v1)) v1)))
          have hn129 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1823, p1824, p1825, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1826, p1827, p1828, p1829, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1830, p1831, p1832, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1833, p1834, p1835, p1836, p1837, p1838, p1839, p1840, p1841, p1842, p1843, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c5 v1 v1 := by
            intro h
            obtain ⟨p1844, p1845, p1846, p1847, p1848, p1849, p1850, p1851, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c6 v1 v1 := by
            intro h
            obtain ⟨p1852, p1853, p1854, p1855, p1856, p1857, p1858, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn129 hn130 hn131 hn132 hn133 hn134]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (op (op (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)))
          have hn135 : ¬ c1 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1859, p1860, p1861, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c2 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1862, p1863, p1864, p1865, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn137 : ¬ c3 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1866, p1867, p1868, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn138 : ¬ c4 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1869, p1870, p1871, p1872, p1873, p1874, p1875, p1876, p1877, p1878, p1879, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn139 : ¬ c5 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1880, p1881, p1882, p1883, p1884, p1885, p1886, p1887, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn140 : ¬ c6 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1) := by
            intro h
            obtain ⟨p1888, p1889, p1890, p1891, p1892, p1893, p1894, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn135 hn136 hn137 hn138 hn139 hn140]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)))
          have hn141 : ¬ c1 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1895, p1896, p1897, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn142 : ¬ c2 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1898, p1899, p1900, p1901, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn143 : ¬ c3 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1902, p1903, p1904, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c4 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1905, p1906, p1907, p1908, p1909, p1910, p1911, p1912, p1913, p1914, p1915, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn145 : ¬ c5 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1916, p1917, p1918, p1919, p1920, p1921, p1922, p1923, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c6 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1924, p1925, p1926, p1927, p1928, p1929, p1930, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn141 hn142 hn143 hn144 hn145 hn146]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)))
          have hn147 : ¬ c1 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1931, p1932, p1933, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn148 : ¬ c2 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1934, p1935, p1936, p1937, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn149 : ¬ c3 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1938, p1939, p1940, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn150 : ¬ c4 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1941, p1942, p1943, p1944, p1945, p1946, p1947, p1948, p1949, p1950, p1951, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn151 : ¬ c5 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1952, p1953, p1954, p1955, p1956, p1957, p1958, p1959, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c6 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1960, p1961, p1962, p1963, p1964, p1965, p1966, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn147 hn148 hn149 hn150 hn151 hn152]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (op v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)))
          have hn153 : ¬ c1 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1967, p1968, p1969, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c2 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1970, p1971, p1972, p1973, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c3 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1974, p1975, p1976, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy156 : c4 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node v1 v1)) v1)) := c4_intro v1 p1791 (node (node p1792 p1791) p1791) p1791 p1791 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) p1791 (node p1792 p1791) p1791 p1791 p1791
          rw [op_c4 hn153 hn154 hn155 hy156]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) = (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)))) (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791))))
          rfl
        · have hn157 : ¬ c4 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p1988, p1989, p1990, p1991, p1992, p1993, p1994, p1995, p1996, p1997, p1998, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997)) (node (node (node (node p1792 (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997))) (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997))) (node (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997)) (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997)))) (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997)))) (node p1994 (node (node (node p1995 p1996) (node p1997 p1997)) p1997)) p1792
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c5 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p2009, p2010, p2011, p2012, p2013, p2014, p2015, p2016, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p2015 (node (node p2011 (node p2012 p2012)) p2012)) (node (node (node (node p1792 (node p2015 (node (node p2011 (node p2012 p2012)) p2012))) (node p2015 (node (node p2011 (node p2012 p2012)) p2012))) (node (node p2015 (node (node p2011 (node p2012 p2012)) p2012)) (node p2015 (node (node p2011 (node p2012 p2012)) p2012)))) (node p2015 (node (node p2011 (node p2012 p2012)) p2012)))) (node p2015 (node (node p2011 (node p2012 p2012)) p2012)) p1792
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c6 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p2027, p2028, p2029, p2030, p2031, p2032, p2033, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p2028 (node (node p2029 (node p2030 p2030)) p2030)) (node (node (node (node p1792 (node p2028 (node (node p2029 (node p2030 p2030)) p2030))) (node p2028 (node (node p2029 (node p2030 p2030)) p2030))) (node (node p2028 (node (node p2029 (node p2030 p2030)) p2030)) (node p2028 (node (node p2029 (node p2030 p2030)) p2030)))) (node p2028 (node (node p2029 (node p2030 p2030)) p2030)))) (node p2028 (node (node p2029 (node p2030 p2030)) p2030)) p1792
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn126 hn127 hm128 hn157 hn158 hn159]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (op (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (op v1 v1)) v1)))
          have hn160 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2044, p2045, p2046, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn161 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2047, p2048, p2049, p2050, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2051, p2052, p2053, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2054, p2055, p2056, p2057, p2058, p2059, p2060, p2061, p2062, p2063, p2064, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c5 v1 v1 := by
            intro h
            obtain ⟨p2065, p2066, p2067, p2068, p2069, p2070, p2071, p2072, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn165 : ¬ c6 v1 v1 := by
            intro h
            obtain ⟨p2073, p2074, p2075, p2076, p2077, p2078, p2079, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn160 hn161 hn162 hn163 hn164 hn165]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (op (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn166 : ¬ c1 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2080, p2081, p2082, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn167 : ¬ c2 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2083, p2084, p2085, p2086, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn168 : ¬ c3 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2087, p2088, p2089, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn169 : ¬ c4 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2090, p2091, p2092, p2093, p2094, p2095, p2096, p2097, p2098, p2099, p2100, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn170 : ¬ c5 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2101, p2102, p2103, p2104, p2105, p2106, p2107, p2108, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn171 : ¬ c6 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p2109, p2110, p2111, p2112, p2113, p2114, p2115, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn166 hn167 hn168 hn169 hn170 hn171]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (op (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn172 : ¬ c1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2116, p2117, p2118, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn173 : ¬ c2 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2119, p2120, p2121, p2122, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn174 : ¬ c3 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn175 : ¬ c4 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2126, p2127, p2128, p2129, p2130, p2131, p2132, p2133, p2134, p2135, p2136, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn176 : ¬ c5 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2137, p2138, p2139, p2140, p2141, p2142, p2143, p2144, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn177 : ¬ c6 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2145, p2146, p2147, p2148, p2149, p2150, p2151, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn172 hn173 hn174 hn175 hn176 hn177]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (op (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn178 : ¬ c1 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2152, p2153, p2154, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c2 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2155, p2156, p2157, p2158, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c3 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2159, p2160, p2161, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn181 : ¬ c4 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2162, p2163, p2164, p2165, p2166, p2167, p2168, p2169, p2170, p2171, p2172, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c5 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2173, p2174, p2175, p2176, p2177, p2178, p2179, p2180, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn183 : ¬ c6 (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2181, p2182, p2183, p2184, p2185, p2186, p2187, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn178 hn179 hn180 hn181 hn182 hn183]
          show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (op v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)))
          have hn184 : ¬ c1 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2188, p2189, p2190, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn185 : ¬ c2 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2191, p2192, p2193, p2194, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn186 : ¬ c3 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2195, p2196, p2197, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm187 : c4 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1))
          · obtain ⟨p2198, p2199, p2200, p2201, p2202, p2203, p2204, p2205, p2206, p2207, p2208, ea187, eb187⟩ := c4_elim hm187
            have e187_0 : (node p2205 p2206) = p1791 := by grind
            subst e187_0
            have e187_1 : v1 = p2198 := by grind
            subst e187_1
            have e187_2 : (node p2205 p2206) = p2199 := by grind
            subst e187_2
            have e187_3 : (node (node p1792 (node p2205 p2206)) (node p2205 p2206)) = p2200 := by grind
            subst e187_3
            have e187_4 : (node p2205 p2206) = p2201 := by grind
            subst e187_4
            have e187_5 : (node p2205 p2206) = p2202 := by grind
            subst e187_5
            have e187_6 : v2 = p2203 := by grind
            subst e187_6
            have e187_7 : (node (node p2205 p2206) (node (node (node (node p1792 (node p2205 p2206)) (node p2205 p2206)) (node (node p2205 p2206) (node p2205 p2206))) (node p2205 p2206))) = p2204 := by grind
            subst e187_7
            have e187_8 : (node (node (node p1792 (node p2205 p2206)) (node p2205 p2206)) (node (node p2205 p2206) (node p2205 p2206))) = p2207 := by grind
            subst e187_8
            have e187_9 : (node (node (node p2205 p2206) (node v2 v2)) v2) = p2208 := by grind
            subst e187_9
            rw [op_c4 hn184 hn185 hn186 hm187]
            show (node (node (node p2205 p2206) (node (node (node (node p1792 (node p2205 p2206)) (node p2205 p2206)) (node (node p2205 p2206) (node p2205 p2206))) (node p2205 p2206))) (node (node (node p2205 p2206) (node v2 v2)) v2)) = (node (node (node p2205 p2206) (node (node (node (node p1792 (node p2205 p2206)) (node p2205 p2206)) (node (node p2205 p2206) (node p2205 p2206))) (node p2205 p2206))) (node (node (node p2205 p2206) (node v2 v2)) v2))
            rfl
          · have hy188 : c5 v1 (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) (node (node (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))) (node v1 v1)) v1)) := c5_intro v1 p1791 (node (node p1792 p1791) p1791) p1791 p1791 v2 (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))
            rw [op_c5 hn184 hn185 hn186 hm187 hy188]
            show (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2)) = (node (node p1791 (node (node (node (node p1792 p1791) p1791) (node p1791 p1791)) p1791)) (node (node p1791 (node v2 v2)) v2))
            rfl
      · by_cases hm189 : c4 v2 v0
        · obtain ⟨p2238, p2239, p2240, p2241, p2242, p2243, p2244, p2245, p2246, p2247, p2248, ea189, eb189⟩ := c4_elim hm189
          have e189_0 : (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = v0 := by grind
          subst e189_0
          have e189_1 : v2 = p2238 := by grind
          subst e189_1
          rw [op_c4 hm1 hm61 hm125 hm189]
          show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (op (op (op (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (op v1 v1)) v1)))
          have hn190 : ¬ c1 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p2270, p2271, p2272, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2272
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c2 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p2276, p2277, p2278, p2279, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node (node p2278 (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241))) (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241))) (node p2243 p2243)) p2243)) (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) p2278 p2243
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn192 : ¬ c3 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) := by
            intro h
            obtain ⟨p2287, p2288, p2289, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c3_intro (node (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241)) (node (node (node (node p2289 (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241))) (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241))) (node (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241)) (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241)))) (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241)))) (node p2239 (node (node (node p2245 p2246) (node p2241 p2241)) p2241)) p2289
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm193 : c4 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))
          · obtain ⟨p2300, p2301, p2302, p2303, p2304, p2305, p2306, p2307, p2308, p2309, p2310, ea193, eb193⟩ := c4_elim hm193
            have e193_0 : (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) = v2 := by grind
            subst e193_0
            have e193_1 : (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) = p2300 := by grind
            subst e193_1
            have e193_2 : p2239 = p2301 := by grind
            subst e193_2
            have e193_3 : p2240 = p2302 := by grind
            subst e193_3
            have e193_4 : p2241 = p2303 := by grind
            subst e193_4
            have e193_5 : p2242 = p2304 := by grind
            subst e193_5
            have e193_6 : p2243 = p2305 := by grind
            subst e193_6
            have e193_7 : p2244 = p2306 := by grind
            subst e193_7
            have e193_8 : p2245 = p2307 := by grind
            subst e193_8
            have e193_9 : p2246 = p2308 := by grind
            subst e193_9
            have e193_10 : p2247 = p2309 := by grind
            subst e193_10
            have e193_11 : p2248 = p2310 := by grind
            subst e193_11
            rw [op_c4 hn190 hn191 hn192 hm193]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (op (op (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (op v1 v1)) v1)))
            have hn194 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2332, p2333, p2334, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn195 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2335, p2336, p2337, p2338, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2339, p2340, p2341, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn197 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2342, p2343, p2344, p2345, p2346, p2347, p2348, p2349, p2350, p2351, p2352, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn198 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p2353, p2354, p2355, p2356, p2357, p2358, p2359, p2360, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn199 : ¬ c6 v1 v1 := by
              intro h
              obtain ⟨p2361, p2362, p2363, p2364, p2365, p2366, p2367, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn194 hn195 hn196 hn197 hn198 hn199]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (op (op (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)))
            have hn200 : ¬ c1 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2368, p2369, p2370, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn201 : ¬ c2 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2371, p2372, p2373, p2374, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn202 : ¬ c3 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2375, p2376, p2377, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn203 : ¬ c4 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2378, p2379, p2380, p2381, p2382, p2383, p2384, p2385, p2386, p2387, p2388, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn204 : ¬ c5 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2389, p2390, p2391, p2392, p2393, p2394, p2395, p2396, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn205 : ¬ c6 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1) := by
              intro h
              obtain ⟨p2397, p2398, p2399, p2400, p2401, p2402, p2403, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn200 hn201 hn202 hn203 hn204 hn205]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)))
            have hn206 : ¬ c1 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2404, p2405, p2406, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn207 : ¬ c2 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2407, p2408, p2409, p2410, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn208 : ¬ c3 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2411, p2412, p2413, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn209 : ¬ c4 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2414, p2415, p2416, p2417, p2418, p2419, p2420, p2421, p2422, p2423, p2424, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn210 : ¬ c5 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2425, p2426, p2427, p2428, p2429, p2430, p2431, p2432, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn211 : ¬ c6 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2433, p2434, p2435, p2436, p2437, p2438, p2439, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn206 hn207 hn208 hn209 hn210 hn211]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)))
            have hn212 : ¬ c1 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2440, p2441, p2442, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn213 : ¬ c2 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2443, p2444, p2445, p2446, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn214 : ¬ c3 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2447, p2448, p2449, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn215 : ¬ c4 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2450, p2451, p2452, p2453, p2454, p2455, p2456, p2457, p2458, p2459, p2460, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn216 : ¬ c5 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2461, p2462, p2463, p2464, p2465, p2466, p2467, p2468, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn217 : ¬ c6 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2469, p2470, p2471, p2472, p2473, p2474, p2475, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn212 hn213 hn214 hn215 hn216 hn217]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (op v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)))
            have hn218 : ¬ c1 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2476, p2477, p2478, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn219 : ¬ c2 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2479, p2480, p2481, p2482, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c3 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2483, p2484, p2485, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2485
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm221 : c4 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1))
            · obtain ⟨p2489, p2490, p2491, p2492, p2493, p2494, p2495, p2496, p2497, p2498, p2499, ea221, eb221⟩ := c4_elim hm221
              have e221_0 : (node p2496 p2497) = p2242 := by grind
              subst e221_0
              have e221_1 : v1 = p2489 := by grind
              subst e221_1
              have e221_2 : (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) = p2490 := by grind
              subst e221_2
              have e221_3 : (node p2496 p2497) = p2491 := by grind
              subst e221_3
              have e221_4 : p2243 = p2492 := by grind
              subst e221_4
              have e221_5 : (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) = p2493 := by grind
              subst e221_5
              have e221_6 : (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)) = p2494 := by grind
              subst e221_6
              have e221_7 : (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) = p2495 := by grind
              subst e221_7
              have e221_8 : p2243 = p2498 := by grind
              subst e221_8
              have e221_9 : p2243 = p2499 := by grind
              subst e221_9
              rw [op_c4 hn218 hn219 hn220 hm221]
              show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)))) = (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node (node p2496 p2497) (node p2243 p2243)) p2243))))
              rfl
            · have hy222 : c5 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node v1 v1)) v1)) := c5_intro v1 (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) p2242 p2243 (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)
              rw [op_c5 hn218 hn219 hn220 hm221 hy222]
              show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) = (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)))) (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243))))
              rfl
          · have hn223 : ¬ c5 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2529, p2530, p2531, p2532, p2533, p2534, p2535, p2536, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2239 p2240 p2241 p2242 p2243 p2244 p2245 p2246 p2247 p2248
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c6 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2558, p2559, p2560, p2561, p2562, p2563, p2564, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2239 p2240 p2241 p2242 p2243 p2244 p2245 p2246 p2247 p2248
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn190 hn191 hn192 hm193 hn223 hn224]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (op (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (op v1 v1)) v1)))
            have hn225 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2586, p2587, p2588, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2589, p2590, p2591, p2592, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn227 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2593, p2594, p2595, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn228 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2596, p2597, p2598, p2599, p2600, p2601, p2602, p2603, p2604, p2605, p2606, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p2607, p2608, p2609, p2610, p2611, p2612, p2613, p2614, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn230 : ¬ c6 v1 v1 := by
              intro h
              obtain ⟨p2615, p2616, p2617, p2618, p2619, p2620, p2621, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn225 hn226 hn227 hn228 hn229 hn230]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (op (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn231 : ¬ c1 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2622, p2623, p2624, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn232 : ¬ c2 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2625, p2626, p2627, p2628, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn233 : ¬ c3 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2629, p2630, p2631, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn234 : ¬ c4 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2632, p2633, p2634, p2635, p2636, p2637, p2638, p2639, p2640, p2641, p2642, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn235 : ¬ c5 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2643, p2644, p2645, p2646, p2647, p2648, p2649, p2650, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn236 : ¬ c6 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1) := by
              intro h
              obtain ⟨p2651, p2652, p2653, p2654, p2655, p2656, p2657, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn231 hn232 hn233 hn234 hn235 hn236]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (op (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn237 : ¬ c1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2658, p2659, p2660, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn238 : ¬ c2 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2661, p2662, p2663, p2664, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn239 : ¬ c3 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2665, p2666, p2667, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn240 : ¬ c4 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2668, p2669, p2670, p2671, p2672, p2673, p2674, p2675, p2676, p2677, p2678, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn241 : ¬ c5 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2679, p2680, p2681, p2682, p2683, p2684, p2685, p2686, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn242 : ¬ c6 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2687, p2688, p2689, p2690, p2691, p2692, p2693, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn237 hn238 hn239 hn240 hn241 hn242]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn243 : ¬ c1 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2694, p2695, p2696, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn244 : ¬ c2 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2697, p2698, p2699, p2700, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn245 : ¬ c3 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2701, p2702, p2703, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn246 : ¬ c4 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2704, p2705, p2706, p2707, p2708, p2709, p2710, p2711, p2712, p2713, p2714, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn247 : ¬ c5 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2715, p2716, p2717, p2718, p2719, p2720, p2721, p2722, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn248 : ¬ c6 (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2723, p2724, p2725, p2726, p2727, p2728, p2729, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn243 hn244 hn245 hn246 hn247 hn248]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (op v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)))
            have hn249 : ¬ c1 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2730, p2731, p2732, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn250 : ¬ c2 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2733, p2734, p2735, p2736, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro v2 (node (node (node p2245 p2246) (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2735
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn251 : ¬ c3 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2740, p2741, p2742, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy252 : c4 v1 (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) (node (node (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))) (node v1 v1)) v1)) := c4_intro v1 (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) p2242 p2243 (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) v2 (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) p2239 (node (node p2240 (node p2241 p2241)) p2241) (node p2242 (node p2243 p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)
            rw [op_c4 hn249 hn250 hn251 hy252]
            show (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2)) = (node (node (node p2239 (node (node p2240 (node p2241 p2241)) p2241)) (node (node p2242 (node p2243 p2243)) p2243)) (node (node (node p2244 (node (node (node p2245 p2246) (node p2247 p2241)) p2248)) (node v2 v2)) v2))
            rfl
        · by_cases hm253 : c5 v2 v0
          · obtain ⟨p2754, p2755, p2756, p2757, p2758, p2759, p2760, p2761, ea253, eb253⟩ := c5_elim hm253
            have e253_0 : (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = v0 := by grind
            subst e253_0
            have e253_1 : v2 = p2754 := by grind
            subst e253_1
            rw [op_c5 hm1 hm61 hm125 hm189 hm253]
            show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (op (op (op (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (op v1 v1)) v1)))
            have hn254 : ¬ c1 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2791, p2792, p2793, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p2793
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn255 : ¬ c2 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2797, p2798, p2799, p2800, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node (node p2799 (node p2755 (node (node p2756 (node p2757 p2757)) p2757))) (node p2755 (node (node p2756 (node p2757 p2757)) p2757))) (node p2759 p2759)) p2759)) (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) p2799 p2759
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn256 : ¬ c3 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2808, p2809, p2810, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c3_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node (node p2810 (node p2755 (node (node p2756 (node p2757 p2757)) p2757))) (node p2755 (node (node p2756 (node p2757 p2757)) p2757))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node p2755 (node (node p2756 (node p2757 p2757)) p2757)))) (node p2755 (node (node p2756 (node p2757 p2757)) p2757)))) (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) p2810
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn257 : ¬ c4 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) := by
              intro h
              obtain ⟨p2821, p2822, p2823, p2824, p2825, p2826, p2827, p2828, p2829, p2830, p2831, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p2755 p2756 p2757 p2758 p2759 p2760 p2828 p2829 p2830 p2831
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm258 : c5 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))
            · obtain ⟨p2853, p2854, p2855, p2856, p2857, p2858, p2859, p2860, ea258, eb258⟩ := c5_elim hm258
              have e258_0 : (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) = v2 := by grind
              subst e258_0
              have e258_1 : (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) = p2853 := by grind
              subst e258_1
              have e258_2 : p2755 = p2854 := by grind
              subst e258_2
              have e258_3 : p2756 = p2855 := by grind
              subst e258_3
              have e258_4 : p2757 = p2856 := by grind
              subst e258_4
              have e258_5 : p2758 = p2857 := by grind
              subst e258_5
              have e258_6 : p2759 = p2858 := by grind
              subst e258_6
              have e258_7 : p2760 = p2859 := by grind
              subst e258_7
              have e258_8 : p2761 = p2860 := by grind
              subst e258_8
              rw [op_c5 hn254 hn255 hn256 hn257 hm258]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (op (op (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (op v1 v1)) v1)))
              have hn259 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2890, p2891, p2892, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2893, p2894, p2895, p2896, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn261 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2897, p2898, p2899, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn262 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2900, p2901, p2902, p2903, p2904, p2905, p2906, p2907, p2908, p2909, p2910, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn263 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p2911, p2912, p2913, p2914, p2915, p2916, p2917, p2918, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn264 : ¬ c6 v1 v1 := by
                intro h
                obtain ⟨p2919, p2920, p2921, p2922, p2923, p2924, p2925, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn259 hn260 hn261 hn262 hn263 hn264]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (op (op (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)))
              have hn265 : ¬ c1 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2926, p2927, p2928, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c2 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2929, p2930, p2931, p2932, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn267 : ¬ c3 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2933, p2934, p2935, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn268 : ¬ c4 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2936, p2937, p2938, p2939, p2940, p2941, p2942, p2943, p2944, p2945, p2946, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c5 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2947, p2948, p2949, p2950, p2951, p2952, p2953, p2954, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn270 : ¬ c6 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1) := by
                intro h
                obtain ⟨p2955, p2956, p2957, p2958, p2959, p2960, p2961, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn265 hn266 hn267 hn268 hn269 hn270]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)))
              have hn271 : ¬ c1 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2962, p2963, p2964, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn272 : ¬ c2 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2965, p2966, p2967, p2968, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn273 : ¬ c3 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2969, p2970, p2971, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn274 : ¬ c4 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2972, p2973, p2974, p2975, p2976, p2977, p2978, p2979, p2980, p2981, p2982, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn275 : ¬ c5 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2983, p2984, p2985, p2986, p2987, p2988, p2989, p2990, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn276 : ¬ c6 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2991, p2992, p2993, p2994, p2995, p2996, p2997, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn271 hn272 hn273 hn274 hn275 hn276]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)))
              have hn277 : ¬ c1 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2998, p2999, p3000, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn278 : ¬ c2 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3001, p3002, p3003, p3004, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn279 : ¬ c3 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3005, p3006, p3007, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c4 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3008, p3009, p3010, p3011, p3012, p3013, p3014, p3015, p3016, p3017, p3018, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c5 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3019, p3020, p3021, p3022, p3023, p3024, p3025, p3026, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c6 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3027, p3028, p3029, p3030, p3031, p3032, p3033, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn277 hn278 hn279 hn280 hn281 hn282]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (op v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)))
              have hn283 : ¬ c1 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3034, p3035, p3036, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c2 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3037, p3038, p3039, p3040, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn285 : ¬ c3 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3041, p3042, p3043, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c1_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p3043
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm286 : c4 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1))
              · obtain ⟨p3047, p3048, p3049, p3050, p3051, p3052, p3053, p3054, p3055, p3056, p3057, ea286, eb286⟩ := c4_elim hm286
                have e286_0 : (node p3054 p3055) = p2758 := by grind
                subst e286_0
                have e286_1 : v1 = p3047 := by grind
                subst e286_1
                have e286_2 : (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) = p3048 := by grind
                subst e286_2
                have e286_3 : (node p3054 p3055) = p3049 := by grind
                subst e286_3
                have e286_4 : p2759 = p3050 := by grind
                subst e286_4
                have e286_5 : (node p2760 p2761) = p3051 := by grind
                subst e286_5
                have e286_6 : (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)) = p3052 := by grind
                subst e286_6
                have e286_7 : (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) = p3053 := by grind
                subst e286_7
                have e286_8 : p2759 = p3056 := by grind
                subst e286_8
                have e286_9 : p2759 = p3057 := by grind
                subst e286_9
                rw [op_c4 hn283 hn284 hn285 hm286]
                show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)))) = (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node (node p3054 p3055) (node p2759 p2759)) p2759))))
                rfl
              · have hy287 : c5 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node v1 v1)) v1)) := c5_intro v1 (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) p2758 p2759 (node p2760 p2761) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)
                rw [op_c5 hn283 hn284 hn285 hm286 hy287]
                show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) = (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)))) (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759))))
                rfl
            · have hn288 : ¬ c6 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3098, p3099, p3100, p3101, p3102, p3103, p3104, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c5_intro (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p2755 p2756 p2757 p2758 p2759 p2760 p2761
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn254 hn255 hn256 hn257 hm258 hn288]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (op (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (op v1 v1)) v1)))
              have hn289 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p3134, p3135, p3136, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn290 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p3137, p3138, p3139, p3140, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn291 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p3141, p3142, p3143, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn292 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p3144, p3145, p3146, p3147, p3148, p3149, p3150, p3151, p3152, p3153, p3154, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn293 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p3155, p3156, p3157, p3158, p3159, p3160, p3161, p3162, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn294 : ¬ c6 v1 v1 := by
                intro h
                obtain ⟨p3163, p3164, p3165, p3166, p3167, p3168, p3169, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn289 hn290 hn291 hn292 hn293 hn294]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (op (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)))
              have hn295 : ¬ c1 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3170, p3171, p3172, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn296 : ¬ c2 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3173, p3174, p3175, p3176, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn297 : ¬ c3 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3177, p3178, p3179, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn298 : ¬ c4 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3180, p3181, p3182, p3183, p3184, p3185, p3186, p3187, p3188, p3189, p3190, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn299 : ¬ c5 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3191, p3192, p3193, p3194, p3195, p3196, p3197, p3198, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn300 : ¬ c6 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3199, p3200, p3201, p3202, p3203, p3204, p3205, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn295 hn296 hn297 hn298 hn299 hn300]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (op (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)))
              have hn301 : ¬ c1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3206, p3207, p3208, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn302 : ¬ c2 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3209, p3210, p3211, p3212, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn303 : ¬ c3 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3213, p3214, p3215, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn304 : ¬ c4 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3216, p3217, p3218, p3219, p3220, p3221, p3222, p3223, p3224, p3225, p3226, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn305 : ¬ c5 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3227, p3228, p3229, p3230, p3231, p3232, p3233, p3234, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn306 : ¬ c6 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3235, p3236, p3237, p3238, p3239, p3240, p3241, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn301 hn302 hn303 hn304 hn305 hn306]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (op (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)))
              have hn307 : ¬ c1 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3242, p3243, p3244, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn308 : ¬ c2 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3245, p3246, p3247, p3248, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn309 : ¬ c3 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3249, p3250, p3251, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn310 : ¬ c4 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3252, p3253, p3254, p3255, p3256, p3257, p3258, p3259, p3260, p3261, p3262, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn311 : ¬ c5 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3263, p3264, p3265, p3266, p3267, p3268, p3269, p3270, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn312 : ¬ c6 (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3271, p3272, p3273, p3274, p3275, p3276, p3277, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn307 hn308 hn309 hn310 hn311 hn312]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (op v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)))
              have hn313 : ¬ c1 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3278, p3279, p3280, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn314 : ¬ c2 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3281, p3282, p3283, p3284, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c1_intro v2 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p3283
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn315 : ¬ c3 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3288, p3289, p3290, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy316 : c4 v1 (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) (node (node (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))) (node v1 v1)) v1)) := c4_intro v1 (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) p2758 p2759 (node p2760 p2761) v2 (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) p2755 (node (node p2756 (node p2757 p2757)) p2757) (node p2758 (node p2759 p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)
              rw [op_c4 hn313 hn314 hn315 hy316]
              show (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2)) = (node (node (node p2755 (node (node p2756 (node p2757 p2757)) p2757)) (node (node p2758 (node p2759 p2759)) p2759)) (node (node (node p2760 p2761) (node v2 v2)) v2))
              rfl
          · by_cases hm317 : c6 v2 v0
            · obtain ⟨p3302, p3303, p3304, p3305, p3306, p3307, p3308, ea317, eb317⟩ := c6_elim hm317
              have e317_0 : (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = v0 := by grind
              subst e317_0
              have e317_1 : v2 = p3302 := by grind
              subst e317_1
              rw [op_c6 hm1 hm61 hm125 hm189 hm253 hm317]
              show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (op (op (op (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (op v1 v1)) v1)))
              have hn318 : ¬ c1 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3345, p3346, p3347, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c1_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3347
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn319 : ¬ c2 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3351, p3352, p3353, p3354, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c2_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node (node p3353 (node p3303 (node (node p3304 (node p3305 p3305)) p3305))) (node p3303 (node (node p3304 (node p3305 p3305)) p3305))) (node p3307 p3307)) p3307)) (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) p3353 p3307
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn320 : ¬ c3 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3362, p3363, p3364, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c3_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node (node p3364 (node p3303 (node (node p3304 (node p3305 p3305)) p3305))) (node p3303 (node (node p3304 (node p3305 p3305)) p3305))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node p3303 (node (node p3304 (node p3305 p3305)) p3305)))) (node p3303 (node (node p3304 (node p3305 p3305)) p3305)))) (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) p3364
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn321 : ¬ c4 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3375, p3376, p3377, p3378, p3379, p3380, p3381, p3382, p3383, p3384, p3385, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3303 p3304 p3305 p3306 p3307 p3381 p3382 p3383 p3384 p3385
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn322 : ¬ c5 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) := by
                intro h
                obtain ⟨p3407, p3408, p3409, p3410, p3411, p3412, p3413, p3414, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c5_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3303 p3304 p3305 p3306 p3307 p3413 p3414
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm323 : c6 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))
              · obtain ⟨p3444, p3445, p3446, p3447, p3448, p3449, p3450, ea323, eb323⟩ := c6_elim hm323
                have e323_0 : (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) = v2 := by grind
                subst e323_0
                have e323_1 : (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) = p3444 := by grind
                subst e323_1
                have e323_2 : p3303 = p3445 := by grind
                subst e323_2
                have e323_3 : p3304 = p3446 := by grind
                subst e323_3
                have e323_4 : p3305 = p3447 := by grind
                subst e323_4
                have e323_5 : p3306 = p3448 := by grind
                subst e323_5
                have e323_6 : p3307 = p3449 := by grind
                subst e323_6
                have e323_7 : p3308 = p3450 := by grind
                subst e323_7
                rw [op_c6 hn318 hn319 hn320 hn321 hn322 hm323]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (op (op (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (op v1 v1)) v1)))
                have hn324 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p3487, p3488, p3489, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn325 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p3490, p3491, p3492, p3493, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn326 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p3494, p3495, p3496, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn327 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p3497, p3498, p3499, p3500, p3501, p3502, p3503, p3504, p3505, p3506, p3507, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn328 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p3508, p3509, p3510, p3511, p3512, p3513, p3514, p3515, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn329 : ¬ c6 v1 v1 := by
                  intro h
                  obtain ⟨p3516, p3517, p3518, p3519, p3520, p3521, p3522, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn324 hn325 hn326 hn327 hn328 hn329]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (op (op (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)))
                have hn330 : ¬ c1 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3523, p3524, p3525, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn331 : ¬ c2 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3526, p3527, p3528, p3529, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn332 : ¬ c3 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3530, p3531, p3532, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn333 : ¬ c4 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3533, p3534, p3535, p3536, p3537, p3538, p3539, p3540, p3541, p3542, p3543, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn334 : ¬ c5 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3544, p3545, p3546, p3547, p3548, p3549, p3550, p3551, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn335 : ¬ c6 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3552, p3553, p3554, p3555, p3556, p3557, p3558, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn330 hn331 hn332 hn333 hn334 hn335]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)))
                have hn336 : ¬ c1 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3559, p3560, p3561, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn337 : ¬ c2 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3562, p3563, p3564, p3565, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn338 : ¬ c3 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3566, p3567, p3568, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn339 : ¬ c4 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3569, p3570, p3571, p3572, p3573, p3574, p3575, p3576, p3577, p3578, p3579, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn340 : ¬ c5 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3580, p3581, p3582, p3583, p3584, p3585, p3586, p3587, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn341 : ¬ c6 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3588, p3589, p3590, p3591, p3592, p3593, p3594, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn336 hn337 hn338 hn339 hn340 hn341]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)))
                have hn342 : ¬ c1 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3595, p3596, p3597, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn343 : ¬ c2 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3598, p3599, p3600, p3601, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn344 : ¬ c3 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3602, p3603, p3604, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn345 : ¬ c4 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3605, p3606, p3607, p3608, p3609, p3610, p3611, p3612, p3613, p3614, p3615, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn346 : ¬ c5 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3616, p3617, p3618, p3619, p3620, p3621, p3622, p3623, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn347 : ¬ c6 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3624, p3625, p3626, p3627, p3628, p3629, p3630, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn342 hn343 hn344 hn345 hn346 hn347]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (op v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)))
                have hn348 : ¬ c1 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3631, p3632, p3633, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn349 : ¬ c2 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3634, p3635, p3636, p3637, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn350 : ¬ c3 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3638, p3639, p3640, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3640
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm351 : c4 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1))
                · obtain ⟨p3644, p3645, p3646, p3647, p3648, p3649, p3650, p3651, p3652, p3653, p3654, ea351, eb351⟩ := c4_elim hm351
                  have e351_0 : (node p3651 p3652) = p3306 := by grind
                  subst e351_0
                  have e351_1 : v1 = p3644 := by grind
                  subst e351_1
                  have e351_2 : (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) = p3645 := by grind
                  subst e351_2
                  have e351_3 : (node p3651 p3652) = p3646 := by grind
                  subst e351_3
                  have e351_4 : p3307 = p3647 := by grind
                  subst e351_4
                  have e351_5 : p3308 = p3648 := by grind
                  subst e351_5
                  have e351_6 : (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)) = p3649 := by grind
                  subst e351_6
                  have e351_7 : (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) = p3650 := by grind
                  subst e351_7
                  have e351_8 : p3307 = p3653 := by grind
                  subst e351_8
                  have e351_9 : p3307 = p3654 := by grind
                  subst e351_9
                  rw [op_c4 hn348 hn349 hn350 hm351]
                  show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)))) = (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node (node p3651 p3652) (node p3307 p3307)) p3307))))
                  rfl
                · have hy352 : c5 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node v1 v1)) v1)) := c5_intro v1 (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) p3306 p3307 p3308 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)
                  rw [op_c5 hn348 hn349 hn350 hm351 hy352]
                  show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) = (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)))) (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307))))
                  rfl
              · rw [op_free hn318 hn319 hn320 hn321 hn322 hm323]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (op (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (op v1 v1)) v1)))
                have hn353 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p3703, p3704, p3705, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn354 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p3706, p3707, p3708, p3709, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn355 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p3710, p3711, p3712, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn356 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p3713, p3714, p3715, p3716, p3717, p3718, p3719, p3720, p3721, p3722, p3723, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn357 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p3724, p3725, p3726, p3727, p3728, p3729, p3730, p3731, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn358 : ¬ c6 v1 v1 := by
                  intro h
                  obtain ⟨p3732, p3733, p3734, p3735, p3736, p3737, p3738, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn353 hn354 hn355 hn356 hn357 hn358]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (op (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)))
                have hn359 : ¬ c1 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3739, p3740, p3741, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn360 : ¬ c2 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3742, p3743, p3744, p3745, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn361 : ¬ c3 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3746, p3747, p3748, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn362 : ¬ c4 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3749, p3750, p3751, p3752, p3753, p3754, p3755, p3756, p3757, p3758, p3759, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn363 : ¬ c5 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3760, p3761, p3762, p3763, p3764, p3765, p3766, p3767, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn364 : ¬ c6 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3768, p3769, p3770, p3771, p3772, p3773, p3774, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn359 hn360 hn361 hn362 hn363 hn364]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (op (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)))
                have hn365 : ¬ c1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3775, p3776, p3777, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn366 : ¬ c2 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3778, p3779, p3780, p3781, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn367 : ¬ c3 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3782, p3783, p3784, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn368 : ¬ c4 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3785, p3786, p3787, p3788, p3789, p3790, p3791, p3792, p3793, p3794, p3795, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn369 : ¬ c5 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3796, p3797, p3798, p3799, p3800, p3801, p3802, p3803, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn370 : ¬ c6 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3804, p3805, p3806, p3807, p3808, p3809, p3810, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn365 hn366 hn367 hn368 hn369 hn370]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (op (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)))
                have hn371 : ¬ c1 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3811, p3812, p3813, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn372 : ¬ c2 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3814, p3815, p3816, p3817, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn373 : ¬ c3 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3818, p3819, p3820, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn374 : ¬ c4 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3821, p3822, p3823, p3824, p3825, p3826, p3827, p3828, p3829, p3830, p3831, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn375 : ¬ c5 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3832, p3833, p3834, p3835, p3836, p3837, p3838, p3839, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn376 : ¬ c6 (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3840, p3841, p3842, p3843, p3844, p3845, p3846, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn371 hn372 hn373 hn374 hn375 hn376]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (op v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)))
                have hn377 : ¬ c1 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3847, p3848, p3849, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn378 : ¬ c2 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3850, p3851, p3852, p3853, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro v2 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3852
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn379 : ¬ c3 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3857, p3858, p3859, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy380 : c4 v1 (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) (node (node (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))) (node v1 v1)) v1)) := c4_intro v1 (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) p3306 p3307 p3308 v2 (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) p3303 (node (node p3304 (node p3305 p3305)) p3305) (node p3306 (node p3307 p3307)) (node (node p3308 (node v2 v2)) v2)
                rw [op_c4 hn377 hn378 hn379 hy380]
                show (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2)) = (node (node (node p3303 (node (node p3304 (node p3305 p3305)) p3305)) (node (node p3306 (node p3307 p3307)) p3307)) (node (node p3308 (node v2 v2)) v2))
                rfl
            · rw [op_free hm1 hm61 hm125 hm189 hm253 hm317]
              show v0 = (op v1 (op v0 (op (op (op (node v2 v0) v0) (op v1 v1)) v1)))
              have hn381 : ¬ c1 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3871, p3872, p3873, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn382 : ¬ c2 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3874, p3875, p3876, p3877, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn383 : ¬ c3 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3878, p3879, p3880, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn384 : ¬ c4 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3881, p3882, p3883, p3884, p3885, p3886, p3887, p3888, p3889, p3890, p3891, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn385 : ¬ c5 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3892, p3893, p3894, p3895, p3896, p3897, p3898, p3899, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn386 : ¬ c6 (node v2 v0) v0 := by
                intro h
                obtain ⟨p3900, p3901, p3902, p3903, p3904, p3905, p3906, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn381 hn382 hn383 hn384 hn385 hn386]
              show v0 = (op v1 (op v0 (op (op (node (node v2 v0) v0) (op v1 v1)) v1)))
              have hn387 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p3907, p3908, p3909, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn388 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p3910, p3911, p3912, p3913, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn389 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p3914, p3915, p3916, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn390 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p3917, p3918, p3919, p3920, p3921, p3922, p3923, p3924, p3925, p3926, p3927, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn391 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p3928, p3929, p3930, p3931, p3932, p3933, p3934, p3935, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn392 : ¬ c6 v1 v1 := by
                intro h
                obtain ⟨p3936, p3937, p3938, p3939, p3940, p3941, p3942, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn387 hn388 hn389 hn390 hn391 hn392]
              show v0 = (op v1 (op v0 (op (op (node (node v2 v0) v0) (node v1 v1)) v1)))
              have hn393 : ¬ c1 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3943, p3944, p3945, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn394 : ¬ c2 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3946, p3947, p3948, p3949, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn395 : ¬ c3 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3950, p3951, p3952, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn396 : ¬ c4 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3953, p3954, p3955, p3956, p3957, p3958, p3959, p3960, p3961, p3962, p3963, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn397 : ¬ c5 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3964, p3965, p3966, p3967, p3968, p3969, p3970, p3971, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn398 : ¬ c6 (node (node v2 v0) v0) (node v1 v1) := by
                intro h
                obtain ⟨p3972, p3973, p3974, p3975, p3976, p3977, p3978, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn393 hn394 hn395 hn396 hn397 hn398]
              show v0 = (op v1 (op v0 (op (node (node (node v2 v0) v0) (node v1 v1)) v1)))
              have hn399 : ¬ c1 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3979, p3980, p3981, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn400 : ¬ c2 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3982, p3983, p3984, p3985, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn401 : ¬ c3 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3986, p3987, p3988, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn402 : ¬ c4 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3989, p3990, p3991, p3992, p3993, p3994, p3995, p3996, p3997, p3998, p3999, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn403 : ¬ c5 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4000, p4001, p4002, p4003, p4004, p4005, p4006, p4007, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn404 : ¬ c6 (node (node (node v2 v0) v0) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4008, p4009, p4010, p4011, p4012, p4013, p4014, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn399 hn400 hn401 hn402 hn403 hn404]
              show v0 = (op v1 (op v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)))
              have hn405 : ¬ c1 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4015, p4016, p4017, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn406 : ¬ c2 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4018, p4019, p4020, p4021, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn407 : ¬ c3 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4022, p4023, p4024, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn408 : ¬ c4 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4025, p4026, p4027, p4028, p4029, p4030, p4031, p4032, p4033, p4034, p4035, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn409 : ¬ c5 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4036, p4037, p4038, p4039, p4040, p4041, p4042, p4043, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn410 : ¬ c6 v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4044, p4045, p4046, p4047, p4048, p4049, p4050, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn405 hn406 hn407 hn408 hn409 hn410]
              show v0 = (op v1 (node v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)))
              have hy411 : c1 v1 (node v0 (node (node (node (node v2 v0) v0) (node v1 v1)) v1)) := c1_intro v1 v0 v2
              rw [op_c1 hy411]
              show v0 = v0
              rfl

end MDLab.TermModel.A101d90d817

#print axioms MDLab.TermModel.A101d90d817.law
