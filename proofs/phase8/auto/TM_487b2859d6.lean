/-!
# A term model for  x = y*(x*((y*x)*(((z*w)*(y*y))*y)))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A487b2859d6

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

/-- rule 1:  X0 * (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0)))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node (l b) (node (node a (l b)) (node (node (l (l (r (r b)))) (node a a)) a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0))) :=
  ⟨a, (l b), (l (l (r (r b)))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0)))  ->  (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) -/
def c2 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) (node (l (l b)) (node (node (l (l (r (r b)))) (node a a)) a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = X0 ∧ b = (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0))) :=
  ⟨a, (l (l b)), (l (r (l b))), (l (l (r (r (l b))))), (l (l (r (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 X0 (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 (node X1 X1)) X1) * (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1))))  ->  (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) ∧ b = (node (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) (node (l (r (l a))) (node (node (l (l (r (r b)))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 X1)) X1) ∧ b = (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r (r b)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node X0 (node X1 X1)) X1) (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node X1 X1)) X1) * (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1))))  ->  (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) ∧ b = (node (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l a))) (node (node (l (l (r (r b)))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node X0 (node X1 X1)) X1) ∧ b = (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (l b))), (l (r (l b))), (l (l (r (r (l b))))), (l (l (r (r b)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 X4 X5 : Tr) : c4 (node (node X0 (node X1 X1)) X1) (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) else if c3 a b then (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) else if c4 a b then (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op v0 (op (op v1 v0) (op (op (op v2 v3) (op v1 v1)) v1)))) := by
  by_cases hm1 : c1 v1 v0
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = v0 := by grind
    subst e1_0
    have e1_1 : v1 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (op v2 v3) (op v1 v1)) v1))))
    by_cases hm2 : c1 v2 v3
    · obtain ⟨p1006, p1007, p1008, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node p1007 (node (node v2 p1007) (node (node p1008 (node v2 v2)) v2))) = v3 := by grind
      subst e2_0
      have e2_1 : v2 = p1006 := by grind
      subst e2_1
      rw [op_c1 hm2]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op p1007 (op v1 v1)) v1))))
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
        obtain ⟨p1015, p1016, p1017, p1018, p1019, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn6 : ¬ c4 v1 v1 := by
        intro h
        obtain ⟨p1023, p1024, p1025, p1026, p1027, p1028, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5 hn6]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op p1007 (node v1 v1)) v1))))
      have hn7 : ¬ c1 p1007 (node v1 v1) := by
        intro h
        obtain ⟨p1029, p1030, p1031, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 p1007 (node v1 v1) := by
        intro h
        obtain ⟨p1032, p1033, p1034, p1035, p1036, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 p1007 (node v1 v1) := by
        intro h
        obtain ⟨p1037, p1038, p1039, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 p1007 (node v1 v1) := by
        intro h
        obtain ⟨p1040, p1041, p1042, p1043, p1044, p1045, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (node p1007 (node v1 v1)) v1))))
      have hn11 : ¬ c1 (node p1007 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node p1007 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, p1053, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node p1007 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node p1007 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1057, p1058, p1059, p1060, p1061, p1062, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (node (node p1007 (node v1 v1)) v1))))
      have hn15 : ¬ c1 p1001 (node (node p1007 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 p1001 (node (node p1007 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, p1070, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 p1001 (node (node p1007 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1071, p1072, p1073, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c4 p1001 (node (node p1007 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1074, p1075, p1076, p1077, p1078, p1079, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1))))
      have hn19 : ¬ c1 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1083, p1084, p1085, p1086, p1087, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c3 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1088, p1089, p1090, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c4 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1091, p1092, p1093, p1094, p1095, p1096, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20 hn21 hn22]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1))))
      have hn23 : ¬ c1 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1))) := by
        intro h
        obtain ⟨p1097, p1098, p1099, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy24 : c2 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node p1007 (node v1 v1)) v1))) := c2_intro v1 p1001 (node v1 p1001) p1002 p1007
      rw [op_c2 hn23 hy24]
      show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1)))
      rfl
    · by_cases hm25 : c2 v2 v3
      · obtain ⟨p1105, p1106, p1107, p1108, p1109, ea25, eb25⟩ := c2_elim hm25
        have e25_0 : (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node p1106 (node (node p1109 (node v2 v2)) v2))) = v3 := by grind
        subst e25_0
        have e25_1 : v2 = p1105 := by grind
        subst e25_1
        rw [op_c2 hm2 hm25]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (op v1 v1)) v1))))
        have hn26 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1118, p1119, p1120, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1121, p1122, p1123, p1124, p1125, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1126, p1127, p1128, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1129, p1130, p1131, p1132, p1133, p1134, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn26 hn27 hn28 hn29]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))))
        have hn30 : ¬ c1 (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c2 (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, p1142, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn32 : ¬ c3 (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c4 (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1) := by
          intro h
          obtain ⟨p1146, p1147, p1148, p1149, p1150, p1151, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn30 hn31 hn32 hn33]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))))
        have hn34 : ¬ c1 (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1152, p1153, p1154, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c2 (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, p1159, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c3 (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1160, p1161, p1162, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c4 (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1163, p1164, p1165, p1166, p1167, p1168, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn34 hn35 hn36 hn37]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))))
        have hn38 : ¬ c1 p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1169, p1170, p1171, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c2 p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1172, p1173, p1174, p1175, p1176, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c3 p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1177, p1178, p1179, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c4 p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1180, p1181, p1182, p1183, p1184, p1185, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn38 hn39 hn40 hn41]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))))
        have hn42 : ¬ c1 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1186, p1187, p1188, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c2 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1189, p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn44 : ¬ c3 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c4 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1197, p1198, p1199, p1200, p1201, p1202, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn42 hn43 hn44 hn45]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))))
        have hn46 : ¬ c1 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
          intro h
          obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy47 : c2 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2))) (node v1 v1)) v1))) := c2_intro v1 p1001 (node v1 p1001) p1002 (node p1106 (node p1107 (node (node p1108 (node v2 v2)) v2)))
        rw [op_c2 hn46 hy47]
        show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1)))
        rfl
      · by_cases hm48 : c3 v2 v3
        · obtain ⟨p1211, p1212, p1213, ea48, eb48⟩ := c3_elim hm48
          have e48_0 : (node (node p1211 (node p1212 p1212)) p1212) = v2 := by grind
          subst e48_0
          have e48_1 : (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node p1212 (node (node p1213 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212))) (node (node p1211 (node p1212 p1212)) p1212)))) = v3 := by grind
          subst e48_1
          rw [op_c3 hm2 hm25 hm48]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (op v1 v1)) v1))))
          have hn49 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1225, p1226, p1227, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1228, p1229, p1230, p1231, p1232, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1233, p1234, p1235, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1236, p1237, p1238, p1239, p1240, p1241, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50 hn51 hn52]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))))
          have hn53 : ¬ c1 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1) := by
            intro h
            obtain ⟨p1242, p1243, p1244, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1) := by
            intro h
            obtain ⟨p1245, p1246, p1247, p1248, p1249, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1) := by
            intro h
            obtain ⟨p1250, p1251, p1252, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn56 : ¬ c4 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1) := by
            intro h
            obtain ⟨p1253, p1254, p1255, p1256, p1257, p1258, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn53 hn54 hn55 hn56]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))))
          have hn57 : ¬ c1 (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn58 : ¬ c2 (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1262, p1263, p1264, p1265, p1266, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c3 (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1267, p1268, p1269, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn60 : ¬ c4 (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1270, p1271, p1272, p1273, p1274, p1275, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn57 hn58 hn59 hn60]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))))
          have hn61 : ¬ c1 p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1276, p1277, p1278, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1279, p1280, p1281, p1282, p1283, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1284, p1285, p1286, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c4 p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1287, p1288, p1289, p1290, p1291, p1292, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63 hn64]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))))
          have hn65 : ¬ c1 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1293, p1294, p1295, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c2 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1296, p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c3 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c4 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1304, p1305, p1306, p1307, p1308, p1309, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn65 hn66 hn67 hn68]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))))
          have hn69 : ¬ c1 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))) := by
            intro h
            obtain ⟨p1310, p1311, p1312, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy70 : c2 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212)) (node v1 v1)) v1))) := c2_intro v1 p1001 (node v1 p1001) p1002 (node (node (node p1211 (node p1212 p1212)) p1212) (node (node p1211 (node p1212 p1212)) p1212))
          rw [op_c2 hn69 hy70]
          show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1)))
          rfl
        · by_cases hm71 : c4 v2 v3
          · obtain ⟨p1318, p1319, p1320, p1321, p1322, p1323, ea71, eb71⟩ := c4_elim hm71
            have e71_0 : (node (node p1318 (node p1319 p1319)) p1319) = v2 := by grind
            subst e71_0
            have e71_1 : (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node p1319 (node (node p1323 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node (node p1318 (node p1319 p1319)) p1319)))) = v3 := by grind
            subst e71_1
            rw [op_c4 hm2 hm25 hm48 hm71]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (op v1 v1)) v1))))
            have hn72 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1341, p1342, p1343, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn73 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1344, p1345, p1346, p1347, p1348, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn74 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1352, p1353, p1354, p1355, p1356, p1357, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn72 hn73 hn74 hn75]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))))
            have hn76 : ¬ c1 (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1) := by
              intro h
              obtain ⟨p1358, p1359, p1360, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c2 (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1) := by
              intro h
              obtain ⟨p1361, p1362, p1363, p1364, p1365, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c3 (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1) := by
              intro h
              obtain ⟨p1366, p1367, p1368, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c4 (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1) := by
              intro h
              obtain ⟨p1369, p1370, p1371, p1372, p1373, p1374, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn76 hn77 hn78 hn79]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))))
            have hn80 : ¬ c1 (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c2 (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1378, p1379, p1380, p1381, p1382, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c3 (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1383, p1384, p1385, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn83 : ¬ c4 (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1386, p1387, p1388, p1389, p1390, p1391, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn80 hn81 hn82 hn83]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))))
            have hn84 : ¬ c1 p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1392, p1393, p1394, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c2 p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1395, p1396, p1397, p1398, p1399, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn86 : ¬ c3 p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1400, p1401, p1402, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c4 p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1403, p1404, p1405, p1406, p1407, p1408, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn84 hn85 hn86 hn87]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))))
            have hn88 : ¬ c1 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1409, p1410, p1411, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn89 : ¬ c2 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1412, p1413, p1414, p1415, p1416, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn90 : ¬ c3 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1417, p1418, p1419, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c4 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1420, p1421, p1422, p1423, p1424, p1425, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn88 hn89 hn90 hn91]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))))
            have hn92 : ¬ c1 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p1426, p1427, p1428, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy93 : c2 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319))) (node v1 v1)) v1))) := c2_intro v1 p1001 (node v1 p1001) p1002 (node (node p1320 (node (node (node p1318 (node p1319 p1319)) p1319) (node (node p1318 (node p1319 p1319)) p1319))) (node p1321 (node (node p1322 (node p1319 p1319)) p1319)))
            rw [op_c2 hn92 hy93]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1)))
            rfl
          · rw [op_free hm2 hm25 hm48 hm71]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node v2 v3) (op v1 v1)) v1))))
            have hn94 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1437, p1438, p1439, p1440, p1441, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1442, p1443, p1444, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1445, p1446, p1447, p1448, p1449, p1450, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn94 hn95 hn96 hn97]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (op (node v2 v3) (node v1 v1)) v1))))
            have hn98 : ¬ c1 (node v2 v3) (node v1 v1) := by
              intro h
              obtain ⟨p1451, p1452, p1453, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c2 (node v2 v3) (node v1 v1) := by
              intro h
              obtain ⟨p1454, p1455, p1456, p1457, p1458, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn100 : ¬ c3 (node v2 v3) (node v1 v1) := by
              intro h
              obtain ⟨p1459, p1460, p1461, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c4 (node v2 v3) (node v1 v1) := by
              intro h
              obtain ⟨p1462, p1463, p1464, p1465, p1466, p1467, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn98 hn99 hn100 hn101]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (op (node (node v2 v3) (node v1 v1)) v1))))
            have hn102 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1468, p1469, p1470, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1471, p1472, p1473, p1474, p1475, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1476, p1477, p1478, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1479, p1480, p1481, p1482, p1483, p1484, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn102 hn103 hn104 hn105]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (op p1001 (node (node (node v2 v3) (node v1 v1)) v1))))
            have hn106 : ¬ c1 p1001 (node (node (node v2 v3) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1485, p1486, p1487, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c2 p1001 (node (node (node v2 v3) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1488, p1489, p1490, p1491, p1492, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c3 p1001 (node (node (node v2 v3) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1493, p1494, p1495, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c4 p1001 (node (node (node v2 v3) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1496, p1497, p1498, p1499, p1500, p1501, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn106 hn107 hn108 hn109]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (op (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1))))
            have hn110 : ¬ c1 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1502, p1503, p1504, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c2 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1505, p1506, p1507, p1508, p1509, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c3 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c4 (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1513, p1514, p1515, p1516, p1517, p1518, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn110 hn111 hn112 hn113]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (op v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1))))
            have hn114 : ¬ c1 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p1519, p1520, p1521, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy115 : c2 v1 (node (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) (node p1001 (node (node (node v2 v3) (node v1 v1)) v1))) := c2_intro v1 p1001 (node v1 p1001) p1002 (node v2 v3)
            rw [op_c2 hn114 hy115]
            show (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1))) = (node p1001 (node (node v1 p1001) (node (node p1002 (node v1 v1)) v1)))
            rfl
  · by_cases hm116 : c2 v1 v0
    · obtain ⟨p1527, p1528, p1529, p1530, p1531, ea116, eb116⟩ := c2_elim hm116
      have e116_0 : (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = v0 := by grind
      subst e116_0
      have e116_1 : v1 = p1527 := by grind
      subst e116_1
      rw [op_c2 hm1 hm116]
      show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (op v2 v3) (op v1 v1)) v1))))
      by_cases hm117 : c1 v2 v3
      · obtain ⟨p1540, p1541, p1542, ea117, eb117⟩ := c1_elim hm117
        have e117_0 : (node p1541 (node (node v2 p1541) (node (node p1542 (node v2 v2)) v2))) = v3 := by grind
        subst e117_0
        have e117_1 : v2 = p1540 := by grind
        subst e117_1
        rw [op_c1 hm117]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op p1541 (op v1 v1)) v1))))
        have hn118 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1549, p1550, p1551, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn119 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1552, p1553, p1554, p1555, p1556, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn120 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1557, p1558, p1559, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn121 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1560, p1561, p1562, p1563, p1564, p1565, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn118 hn119 hn120 hn121]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op p1541 (node v1 v1)) v1))))
        have hn122 : ¬ c1 p1541 (node v1 v1) := by
          intro h
          obtain ⟨p1566, p1567, p1568, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn123 : ¬ c2 p1541 (node v1 v1) := by
          intro h
          obtain ⟨p1569, p1570, p1571, p1572, p1573, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn124 : ¬ c3 p1541 (node v1 v1) := by
          intro h
          obtain ⟨p1574, p1575, p1576, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn125 : ¬ c4 p1541 (node v1 v1) := by
          intro h
          obtain ⟨p1577, p1578, p1579, p1580, p1581, p1582, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn122 hn123 hn124 hn125]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (node p1541 (node v1 v1)) v1))))
        have hn126 : ¬ c1 (node p1541 (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1583, p1584, p1585, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn127 : ¬ c2 (node p1541 (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1586, p1587, p1588, p1589, p1590, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn128 : ¬ c3 (node p1541 (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1591, p1592, p1593, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn129 : ¬ c4 (node p1541 (node v1 v1)) v1 := by
          intro h
          obtain ⟨p1594, p1595, p1596, p1597, p1598, p1599, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn126 hn127 hn128 hn129]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1))))
        have hn130 : ¬ c1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1600, p1601, p1602, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn131 : ¬ c2 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1603, p1604, p1605, p1606, p1607, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn132 : ¬ c3 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1608, p1609, p1610, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn133 : ¬ c4 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1) := by
          intro h
          obtain ⟨p1611, p1612, p1613, p1614, p1615, p1616, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn130 hn131 hn132 hn133]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1))))
        have hn134 : ¬ c1 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1617, p1618, p1619, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn135 : ¬ c2 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1620, p1621, p1622, p1623, p1624, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn136 : ¬ c3 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1625, p1626, p1627, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn137 : ¬ c4 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1)) := by
          intro h
          obtain ⟨p1628, p1629, p1630, p1631, p1632, p1633, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn134 hn135 hn136 hn137]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1))))
        have hn138 : ¬ c1 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1))) := by
          intro h
          obtain ⟨p1634, p1635, p1636, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy139 : c2 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node p1541 (node v1 v1)) v1))) := c2_intro v1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) p1528 p1531 p1541
        rw [op_c2 hn138 hy139]
        show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1)))
        rfl
      · by_cases hm140 : c2 v2 v3
        · obtain ⟨p1642, p1643, p1644, p1645, p1646, ea140, eb140⟩ := c2_elim hm140
          have e140_0 : (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node p1643 (node (node p1646 (node v2 v2)) v2))) = v3 := by grind
          subst e140_0
          have e140_1 : v2 = p1642 := by grind
          subst e140_1
          rw [op_c2 hm117 hm140]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (op v1 v1)) v1))))
          have hn141 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn142 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1661, p1662, p1663, p1664, p1665, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn143 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1666, p1667, p1668, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1669, p1670, p1671, p1672, p1673, p1674, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn141 hn142 hn143 hn144]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))))
          have hn145 : ¬ c1 (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1675, p1676, p1677, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c2 (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1678, p1679, p1680, p1681, p1682, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c3 (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1683, p1684, p1685, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn148 : ¬ c4 (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1) := by
            intro h
            obtain ⟨p1686, p1687, p1688, p1689, p1690, p1691, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn145 hn146 hn147 hn148]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))))
          have hn149 : ¬ c1 (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1692, p1693, p1694, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn150 : ¬ c2 (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1695, p1696, p1697, p1698, p1699, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn151 : ¬ c3 (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1700, p1701, p1702, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c4 (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p1703, p1704, p1705, p1706, p1707, p1708, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn149 hn150 hn151 hn152]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))))
          have hn153 : ¬ c1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1709, p1710, p1711, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c2 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1712, p1713, p1714, p1715, p1716, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c3 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1717, p1718, p1719, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c4 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p1720, p1721, p1722, p1723, p1724, p1725, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn153 hn154 hn155 hn156]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))))
          have hn157 : ¬ c1 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1726, p1727, p1728, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c2 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1729, p1730, p1731, p1732, p1733, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c3 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1734, p1735, p1736, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c4 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p1737, p1738, p1739, p1740, p1741, p1742, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn157 hn158 hn159 hn160]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))))
          have hn161 : ¬ c1 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
            intro h
            obtain ⟨p1743, p1744, p1745, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy162 : c2 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2))) (node v1 v1)) v1))) := c2_intro v1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) p1528 p1531 (node p1643 (node p1644 (node (node p1645 (node v2 v2)) v2)))
          rw [op_c2 hn161 hy162]
          show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1)))
          rfl
        · by_cases hm163 : c3 v2 v3
          · obtain ⟨p1751, p1752, p1753, ea163, eb163⟩ := c3_elim hm163
            have e163_0 : (node (node p1751 (node p1752 p1752)) p1752) = v2 := by grind
            subst e163_0
            have e163_1 : (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node p1752 (node (node p1753 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752))) (node (node p1751 (node p1752 p1752)) p1752)))) = v3 := by grind
            subst e163_1
            rw [op_c3 hm117 hm140 hm163]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (op v1 v1)) v1))))
            have hn164 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1768, p1769, p1770, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1771, p1772, p1773, p1774, p1775, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1776, p1777, p1778, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1779, p1780, p1781, p1782, p1783, p1784, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn164 hn165 hn166 hn167]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))))
            have hn168 : ¬ c1 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1) := by
              intro h
              obtain ⟨p1785, p1786, p1787, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1) := by
              intro h
              obtain ⟨p1788, p1789, p1790, p1791, p1792, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1) := by
              intro h
              obtain ⟨p1793, p1794, p1795, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c4 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1) := by
              intro h
              obtain ⟨p1796, p1797, p1798, p1799, p1800, p1801, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn168 hn169 hn170 hn171]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))))
            have hn172 : ¬ c1 (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1805, p1806, p1807, p1808, p1809, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1810, p1811, p1812, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p1813, p1814, p1815, p1816, p1817, p1818, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn172 hn173 hn174 hn175]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))))
            have hn176 : ¬ c1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1819, p1820, p1821, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1822, p1823, p1824, p1825, p1826, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1827, p1828, p1829, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p1830, p1831, p1832, p1833, p1834, p1835, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))))
            have hn180 : ¬ c1 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1836, p1837, p1838, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn181 : ¬ c2 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1839, p1840, p1841, p1842, p1843, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c3 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1844, p1845, p1846, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c4 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p1847, p1848, p1849, p1850, p1851, p1852, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn180 hn181 hn182 hn183]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))))
            have hn184 : ¬ c1 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p1853, p1854, p1855, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy185 : c2 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752)) (node v1 v1)) v1))) := c2_intro v1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) p1528 p1531 (node (node (node p1751 (node p1752 p1752)) p1752) (node (node p1751 (node p1752 p1752)) p1752))
            rw [op_c2 hn184 hy185]
            show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1)))
            rfl
          · by_cases hm186 : c4 v2 v3
            · obtain ⟨p1861, p1862, p1863, p1864, p1865, p1866, ea186, eb186⟩ := c4_elim hm186
              have e186_0 : (node (node p1861 (node p1862 p1862)) p1862) = v2 := by grind
              subst e186_0
              have e186_1 : (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node p1862 (node (node p1866 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node (node p1861 (node p1862 p1862)) p1862)))) = v3 := by grind
              subst e186_1
              rw [op_c4 hm117 hm140 hm163 hm186]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (op v1 v1)) v1))))
              have hn187 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p1887, p1888, p1889, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p1890, p1891, p1892, p1893, p1894, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p1895, p1896, p1897, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn190 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p1898, p1899, p1900, p1901, p1902, p1903, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn187 hn188 hn189 hn190]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))))
              have hn191 : ¬ c1 (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1) := by
                intro h
                obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn192 : ¬ c2 (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1) := by
                intro h
                obtain ⟨p1907, p1908, p1909, p1910, p1911, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c3 (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1) := by
                intro h
                obtain ⟨p1912, p1913, p1914, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c4 (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1) := by
                intro h
                obtain ⟨p1915, p1916, p1917, p1918, p1919, p1920, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn191 hn192 hn193 hn194]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))))
              have hn195 : ¬ c1 (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p1921, p1922, p1923, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn196 : ¬ c2 (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p1924, p1925, p1926, p1927, p1928, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn197 : ¬ c3 (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p1929, p1930, p1931, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn198 : ¬ c4 (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p1932, p1933, p1934, p1935, p1936, p1937, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn195 hn196 hn197 hn198]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))))
              have hn199 : ¬ c1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p1938, p1939, p1940, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn200 : ¬ c2 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p1941, p1942, p1943, p1944, p1945, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn201 : ¬ c3 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p1946, p1947, p1948, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c4 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p1949, p1950, p1951, p1952, p1953, p1954, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn199 hn200 hn201 hn202]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))))
              have hn203 : ¬ c1 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p1955, p1956, p1957, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn204 : ¬ c2 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p1958, p1959, p1960, p1961, p1962, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn205 : ¬ c3 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p1963, p1964, p1965, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c4 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p1966, p1967, p1968, p1969, p1970, p1971, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn203 hn204 hn205 hn206]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))))
              have hn207 : ¬ c1 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p1972, p1973, p1974, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy208 : c2 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862))) (node v1 v1)) v1))) := c2_intro v1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) p1528 p1531 (node (node p1863 (node (node (node p1861 (node p1862 p1862)) p1862) (node (node p1861 (node p1862 p1862)) p1862))) (node p1864 (node (node p1865 (node p1862 p1862)) p1862)))
              rw [op_c2 hn207 hy208]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1)))
              rfl
            · rw [op_free hm117 hm140 hm163 hm186]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node v2 v3) (op v1 v1)) v1))))
              have hn209 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p1980, p1981, p1982, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn210 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p1983, p1984, p1985, p1986, p1987, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p1988, p1989, p1990, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p1991, p1992, p1993, p1994, p1995, p1996, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn209 hn210 hn211 hn212]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (op (node v2 v3) (node v1 v1)) v1))))
              have hn213 : ¬ c1 (node v2 v3) (node v1 v1) := by
                intro h
                obtain ⟨p1997, p1998, p1999, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn214 : ¬ c2 (node v2 v3) (node v1 v1) := by
                intro h
                obtain ⟨p2000, p2001, p2002, p2003, p2004, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn215 : ¬ c3 (node v2 v3) (node v1 v1) := by
                intro h
                obtain ⟨p2005, p2006, p2007, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn216 : ¬ c4 (node v2 v3) (node v1 v1) := by
                intro h
                obtain ⟨p2008, p2009, p2010, p2011, p2012, p2013, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn213 hn214 hn215 hn216]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (op (node (node v2 v3) (node v1 v1)) v1))))
              have hn217 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2014, p2015, p2016, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn218 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2017, p2018, p2019, p2020, p2021, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn219 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2022, p2023, p2024, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn220 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2025, p2026, p2027, p2028, p2029, p2030, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn217 hn218 hn219 hn220]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (op (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
              have hn221 : ¬ c1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2031, p2032, p2033, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c2 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2034, p2035, p2036, p2037, p2038, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn223 : ¬ c3 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2039, p2040, p2041, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn224 : ¬ c4 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2042, p2043, p2044, p2045, p2046, p2047, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn221 hn222 hn223 hn224]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (op (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
              have hn225 : ¬ c1 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2048, p2049, p2050, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn226 : ¬ c2 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2051, p2052, p2053, p2054, p2055, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn227 : ¬ c3 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2056, p2057, p2058, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn228 : ¬ c4 (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2059, p2060, p2061, p2062, p2063, p2064, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn225 hn226 hn227 hn228]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (op v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
              have hn229 : ¬ c1 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p2065, p2066, p2067, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy230 : c2 v1 (node (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))) := c2_intro v1 (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) p1528 p1531 (node v2 v3)
              rw [op_c2 hn229 hy230]
              show (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1))) = (node (node p1528 (node p1529 (node (node p1530 (node v1 v1)) v1))) (node p1528 (node (node p1531 (node v1 v1)) v1)))
              rfl
    · by_cases hm231 : c3 v1 v0
      · obtain ⟨p2073, p2074, p2075, ea231, eb231⟩ := c3_elim hm231
        have e231_0 : (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = v0 := by grind
        subst e231_0
        have e231_1 : (node (node p2073 (node p2074 p2074)) p2074) = v1 := by grind
        subst e231_1
        rw [op_c3 hm1 hm116 hm231]
        show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (op v2 v3) (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
        by_cases hm232 : c1 v2 v3
        · obtain ⟨p2087, p2088, p2089, ea232, eb232⟩ := c1_elim hm232
          have e232_0 : (node p2088 (node (node v2 p2088) (node (node p2089 (node v2 v2)) v2))) = v3 := by grind
          subst e232_0
          have e232_1 : v2 = p2087 := by grind
          subst e232_1
          rw [op_c1 hm232]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op p2088 (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn233 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2101, p2102, p2103, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn234 : ¬ c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2104, p2105, p2106, p2107, p2108, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn235 : ¬ c3 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2109, p2110, p2111, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn236 : ¬ c4 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2112, p2113, p2114, p2115, p2116, p2117, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn233 hn234 hn235 hn236]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn237 : ¬ c1 p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2118, p2119, p2120, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn238 : ¬ c2 p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2121, p2122, p2123, p2124, p2125, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn239 : ¬ c3 p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2126, p2127, p2128, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn240 : ¬ c4 p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2129, p2130, p2131, p2132, p2133, p2134, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn237 hn238 hn239 hn240]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn241 : ¬ c1 (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2135, p2136, p2137, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn242 : ¬ c2 (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2138, p2139, p2140, p2141, p2142, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn243 : ¬ c3 (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2143, p2144, p2145, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn244 : ¬ c4 (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
            intro h
            obtain ⟨p2146, p2147, p2148, p2149, p2150, p2151, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn241 hn242 hn243 hn244]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn245 : ¬ c1 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2152, p2153, p2154, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn246 : ¬ c2 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2155, p2156, p2157, p2158, p2159, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn247 : ¬ c3 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2160, p2161, p2162, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn248 : ¬ c4 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
            intro h
            obtain ⟨p2163, p2164, p2165, p2166, p2167, p2168, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn245 hn246 hn247 hn248]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn249 : ¬ c1 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
            intro h
            obtain ⟨p2169, p2170, p2171, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn250 : ¬ c2 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
            intro h
            obtain ⟨p2172, p2173, p2174, p2175, p2176, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn251 : ¬ c3 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
            intro h
            obtain ⟨p2177, p2178, p2179, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn252 : ¬ c4 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
            intro h
            obtain ⟨p2180, p2181, p2182, p2183, p2184, p2185, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn249 hn250 hn251 hn252]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
          have hn253 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := by
            intro h
            obtain ⟨p2186, p2187, p2188, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy254 : c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node p2088 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := c2_intro (node (node p2073 (node p2074 p2074)) p2074) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) p2074 p2075 p2088
          rw [op_c2 hn253 hy254]
          show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))))
          rfl
        · by_cases hm255 : c2 v2 v3
          · obtain ⟨p2194, p2195, p2196, p2197, p2198, ea255, eb255⟩ := c2_elim hm255
            have e255_0 : (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node p2195 (node (node p2198 (node v2 v2)) v2))) = v3 := by grind
            subst e255_0
            have e255_1 : v2 = p2194 := by grind
            subst e255_1
            rw [op_c2 hm232 hm255]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn256 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2215, p2216, p2217, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn257 : ¬ c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2218, p2219, p2220, p2221, p2222, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn258 : ¬ c3 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2223, p2224, p2225, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn259 : ¬ c4 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2226, p2227, p2228, p2229, p2230, p2231, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn256 hn257 hn258 hn259]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn260 : ¬ c1 (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2232, p2233, p2234, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn261 : ¬ c2 (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2235, p2236, p2237, p2238, p2239, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn262 : ¬ c3 (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2240, p2241, p2242, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn263 : ¬ c4 (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2243, p2244, p2245, p2246, p2247, p2248, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn260 hn261 hn262 hn263]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn264 : ¬ c1 (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2249, p2250, p2251, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn265 : ¬ c2 (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2252, p2253, p2254, p2255, p2256, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn266 : ¬ c3 (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2257, p2258, p2259, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn267 : ¬ c4 (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
              intro h
              obtain ⟨p2260, p2261, p2262, p2263, p2264, p2265, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn264 hn265 hn266 hn267]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn268 : ¬ c1 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2266, p2267, p2268, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn269 : ¬ c2 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2269, p2270, p2271, p2272, p2273, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn270 : ¬ c3 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2274, p2275, p2276, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn271 : ¬ c4 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
              intro h
              obtain ⟨p2277, p2278, p2279, p2280, p2281, p2282, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn268 hn269 hn270 hn271]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn272 : ¬ c1 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
              intro h
              obtain ⟨p2283, p2284, p2285, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn273 : ¬ c2 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
              intro h
              obtain ⟨p2286, p2287, p2288, p2289, p2290, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn274 : ¬ c3 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
              intro h
              obtain ⟨p2291, p2292, p2293, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn275 : ¬ c4 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
              intro h
              obtain ⟨p2294, p2295, p2296, p2297, p2298, p2299, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn272 hn273 hn274 hn275]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
            have hn276 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := by
              intro h
              obtain ⟨p2300, p2301, p2302, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy277 : c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := c2_intro (node (node p2073 (node p2074 p2074)) p2074) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) p2074 p2075 (node p2195 (node p2196 (node (node p2197 (node v2 v2)) v2)))
            rw [op_c2 hn276 hy277]
            show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))))
            rfl
          · by_cases hm278 : c3 v2 v3
            · obtain ⟨p2308, p2309, p2310, ea278, eb278⟩ := c3_elim hm278
              have e278_0 : (node (node p2308 (node p2309 p2309)) p2309) = v2 := by grind
              subst e278_0
              have e278_1 : (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node p2309 (node (node p2310 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309))) (node (node p2308 (node p2309 p2309)) p2309)))) = v3 := by grind
              subst e278_1
              rw [op_c3 hm232 hm255 hm278]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn279 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2330, p2331, p2332, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2333, p2334, p2335, p2336, p2337, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c3 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2338, p2339, p2340, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c4 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2341, p2342, p2343, p2344, p2345, p2346, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn279 hn280 hn281 hn282]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn283 : ¬ c1 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2347, p2348, p2349, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c2 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2350, p2351, p2352, p2353, p2354, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn285 : ¬ c3 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2355, p2356, p2357, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn286 : ¬ c4 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2358, p2359, p2360, p2361, p2362, p2363, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn283 hn284 hn285 hn286]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn287 : ¬ c1 (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2364, p2365, p2366, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn288 : ¬ c2 (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2367, p2368, p2369, p2370, p2371, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn289 : ¬ c3 (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2372, p2373, p2374, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn290 : ¬ c4 (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                intro h
                obtain ⟨p2375, p2376, p2377, p2378, p2379, p2380, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn287 hn288 hn289 hn290]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn291 : ¬ c1 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2381, p2382, p2383, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn292 : ¬ c2 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2384, p2385, p2386, p2387, p2388, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn293 : ¬ c3 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2389, p2390, p2391, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn294 : ¬ c4 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                intro h
                obtain ⟨p2392, p2393, p2394, p2395, p2396, p2397, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn291 hn292 hn293 hn294]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn295 : ¬ c1 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                intro h
                obtain ⟨p2398, p2399, p2400, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn296 : ¬ c2 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                intro h
                obtain ⟨p2401, p2402, p2403, p2404, p2405, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn297 : ¬ c3 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                intro h
                obtain ⟨p2406, p2407, p2408, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn298 : ¬ c4 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                intro h
                obtain ⟨p2409, p2410, p2411, p2412, p2413, p2414, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn295 hn296 hn297 hn298]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
              have hn299 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := by
                intro h
                obtain ⟨p2415, p2416, p2417, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy300 : c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309)) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := c2_intro (node (node p2073 (node p2074 p2074)) p2074) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) p2074 p2075 (node (node (node p2308 (node p2309 p2309)) p2309) (node (node p2308 (node p2309 p2309)) p2309))
              rw [op_c2 hn299 hy300]
              show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))))
              rfl
            · by_cases hm301 : c4 v2 v3
              · obtain ⟨p2423, p2424, p2425, p2426, p2427, p2428, ea301, eb301⟩ := c4_elim hm301
                have e301_0 : (node (node p2423 (node p2424 p2424)) p2424) = v2 := by grind
                subst e301_0
                have e301_1 : (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node p2424 (node (node p2428 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node (node p2423 (node p2424 p2424)) p2424)))) = v3 := by grind
                subst e301_1
                rw [op_c4 hm232 hm255 hm278 hm301]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn302 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2454, p2455, p2456, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn303 : ¬ c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2457, p2458, p2459, p2460, p2461, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn304 : ¬ c3 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2462, p2463, p2464, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn305 : ¬ c4 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2465, p2466, p2467, p2468, p2469, p2470, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn302 hn303 hn304 hn305]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn306 : ¬ c1 (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2471, p2472, p2473, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn307 : ¬ c2 (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2474, p2475, p2476, p2477, p2478, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn308 : ¬ c3 (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2479, p2480, p2481, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn309 : ¬ c4 (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2482, p2483, p2484, p2485, p2486, p2487, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn306 hn307 hn308 hn309]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn310 : ¬ c1 (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2488, p2489, p2490, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn311 : ¬ c2 (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2491, p2492, p2493, p2494, p2495, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn312 : ¬ c3 (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2496, p2497, p2498, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn313 : ¬ c4 (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2499, p2500, p2501, p2502, p2503, p2504, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn310 hn311 hn312 hn313]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn314 : ¬ c1 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2505, p2506, p2507, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn315 : ¬ c2 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2508, p2509, p2510, p2511, p2512, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn316 : ¬ c3 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2513, p2514, p2515, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn317 : ¬ c4 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2516, p2517, p2518, p2519, p2520, p2521, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn314 hn315 hn316 hn317]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn318 : ¬ c1 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2522, p2523, p2524, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn319 : ¬ c2 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2525, p2526, p2527, p2528, p2529, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn320 : ¬ c3 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2530, p2531, p2532, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn321 : ¬ c4 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2533, p2534, p2535, p2536, p2537, p2538, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn318 hn319 hn320 hn321]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn322 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := by
                  intro h
                  obtain ⟨p2539, p2540, p2541, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy323 : c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424))) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := c2_intro (node (node p2073 (node p2074 p2074)) p2074) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) p2074 p2075 (node (node p2425 (node (node (node p2423 (node p2424 p2424)) p2424) (node (node p2423 (node p2424 p2424)) p2424))) (node p2426 (node (node p2427 (node p2424 p2424)) p2424)))
                rw [op_c2 hn322 hy323]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))))
                rfl
              · rw [op_free hm232 hm255 hm278 hm301]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node v2 v3) (op (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn324 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2547, p2548, p2549, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn325 : ¬ c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2550, p2551, p2552, p2553, p2554, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn326 : ¬ c3 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2555, p2556, p2557, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn327 : ¬ c4 (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2558, p2559, p2560, p2561, p2562, p2563, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn324 hn325 hn326 hn327]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (op (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn328 : ¬ c1 (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2564, p2565, p2566, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn329 : ¬ c2 (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2567, p2568, p2569, p2570, p2571, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn330 : ¬ c3 (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2572, p2573, p2574, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn331 : ¬ c4 (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2575, p2576, p2577, p2578, p2579, p2580, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn328 hn329 hn330 hn331]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (op (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn332 : ¬ c1 (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2581, p2582, p2583, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn333 : ¬ c2 (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2584, p2585, p2586, p2587, p2588, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn334 : ¬ c3 (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2589, p2590, p2591, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn335 : ¬ c4 (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074) := by
                  intro h
                  obtain ⟨p2592, p2593, p2594, p2595, p2596, p2597, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn332 hn333 hn334 hn335]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (op (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn336 : ¬ c1 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2598, p2599, p2600, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn337 : ¬ c2 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2601, p2602, p2603, p2604, p2605, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn338 : ¬ c3 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2606, p2607, p2608, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn339 : ¬ c4 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)) := by
                  intro h
                  obtain ⟨p2609, p2610, p2611, p2612, p2613, p2614, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn336 hn337 hn338 hn339]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (op (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn340 : ¬ c1 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2615, p2616, p2617, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn341 : ¬ c2 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2618, p2619, p2620, p2621, p2622, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn342 : ¬ c3 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2623, p2624, p2625, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn343 : ¬ c4 (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))) := by
                  intro h
                  obtain ⟨p2626, p2627, p2628, p2629, p2630, p2631, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn340 hn341 hn342 hn343]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (op (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))))
                have hn344 : ¬ c1 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := by
                  intro h
                  obtain ⟨p2632, p2633, p2634, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy345 : c2 (node (node p2073 (node p2074 p2074)) p2074) (node (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node (node (node v2 v3) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) := c2_intro (node (node p2073 (node p2074 p2074)) p2074) (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) p2074 p2075 (node v2 v3)
                rw [op_c2 hn344 hy345]
                show (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074)))) = (node (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074)) (node p2074 (node (node p2075 (node (node (node p2073 (node p2074 p2074)) p2074) (node (node p2073 (node p2074 p2074)) p2074))) (node (node p2073 (node p2074 p2074)) p2074))))
                rfl
      · by_cases hm346 : c4 v1 v0
        · obtain ⟨p2640, p2641, p2642, p2643, p2644, p2645, ea346, eb346⟩ := c4_elim hm346
          have e346_0 : (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = v0 := by grind
          subst e346_0
          have e346_1 : (node (node p2640 (node p2641 p2641)) p2641) = v1 := by grind
          subst e346_1
          rw [op_c4 hm1 hm116 hm231 hm346]
          show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (op v2 v3) (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
          by_cases hm347 : c1 v2 v3
          · obtain ⟨p2663, p2664, p2665, ea347, eb347⟩ := c1_elim hm347
            have e347_0 : (node p2664 (node (node v2 p2664) (node (node p2665 (node v2 v2)) v2))) = v3 := by grind
            subst e347_0
            have e347_1 : v2 = p2663 := by grind
            subst e347_1
            rw [op_c1 hm347]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op p2664 (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn348 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2680, p2681, p2682, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn349 : ¬ c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2683, p2684, p2685, p2686, p2687, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn350 : ¬ c3 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2688, p2689, p2690, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn351 : ¬ c4 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2691, p2692, p2693, p2694, p2695, p2696, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn348 hn349 hn350 hn351]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn352 : ¬ c1 p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2697, p2698, p2699, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn353 : ¬ c2 p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2700, p2701, p2702, p2703, p2704, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn354 : ¬ c3 p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2705, p2706, p2707, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn355 : ¬ c4 p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2708, p2709, p2710, p2711, p2712, p2713, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn352 hn353 hn354 hn355]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn356 : ¬ c1 (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2714, p2715, p2716, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn357 : ¬ c2 (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2717, p2718, p2719, p2720, p2721, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn358 : ¬ c3 (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2722, p2723, p2724, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn359 : ¬ c4 (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
              intro h
              obtain ⟨p2725, p2726, p2727, p2728, p2729, p2730, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn356 hn357 hn358 hn359]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn360 : ¬ c1 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2731, p2732, p2733, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn361 : ¬ c2 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2734, p2735, p2736, p2737, p2738, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn362 : ¬ c3 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2739, p2740, p2741, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn363 : ¬ c4 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
              intro h
              obtain ⟨p2742, p2743, p2744, p2745, p2746, p2747, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn360 hn361 hn362 hn363]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn364 : ¬ c1 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
              intro h
              obtain ⟨p2748, p2749, p2750, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn365 : ¬ c2 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
              intro h
              obtain ⟨p2751, p2752, p2753, p2754, p2755, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn366 : ¬ c3 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
              intro h
              obtain ⟨p2756, p2757, p2758, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn367 : ¬ c4 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
              intro h
              obtain ⟨p2759, p2760, p2761, p2762, p2763, p2764, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn364 hn365 hn366 hn367]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
            have hn368 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := by
              intro h
              obtain ⟨p2765, p2766, p2767, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy369 : c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node p2664 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := c2_intro (node (node p2640 (node p2641 p2641)) p2641) (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) p2641 p2645 p2664
            rw [op_c2 hn368 hy369]
            show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))))
            rfl
          · by_cases hm370 : c2 v2 v3
            · obtain ⟨p2773, p2774, p2775, p2776, p2777, ea370, eb370⟩ := c2_elim hm370
              have e370_0 : (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node p2774 (node (node p2777 (node v2 v2)) v2))) = v3 := by grind
              subst e370_0
              have e370_1 : v2 = p2773 := by grind
              subst e370_1
              rw [op_c2 hm347 hm370]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn371 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2797, p2798, p2799, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn372 : ¬ c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2800, p2801, p2802, p2803, p2804, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn373 : ¬ c3 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2805, p2806, p2807, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn374 : ¬ c4 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2808, p2809, p2810, p2811, p2812, p2813, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn371 hn372 hn373 hn374]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn375 : ¬ c1 (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2814, p2815, p2816, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn376 : ¬ c2 (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2817, p2818, p2819, p2820, p2821, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn377 : ¬ c3 (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2822, p2823, p2824, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn378 : ¬ c4 (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2825, p2826, p2827, p2828, p2829, p2830, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn375 hn376 hn377 hn378]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn379 : ¬ c1 (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2831, p2832, p2833, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn380 : ¬ c2 (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2834, p2835, p2836, p2837, p2838, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn381 : ¬ c3 (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2839, p2840, p2841, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn382 : ¬ c4 (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                intro h
                obtain ⟨p2842, p2843, p2844, p2845, p2846, p2847, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn379 hn380 hn381 hn382]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn383 : ¬ c1 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2848, p2849, p2850, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn384 : ¬ c2 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2851, p2852, p2853, p2854, p2855, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn385 : ¬ c3 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2856, p2857, p2858, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn386 : ¬ c4 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                intro h
                obtain ⟨p2859, p2860, p2861, p2862, p2863, p2864, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn383 hn384 hn385 hn386]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn387 : ¬ c1 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                intro h
                obtain ⟨p2865, p2866, p2867, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn388 : ¬ c2 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                intro h
                obtain ⟨p2868, p2869, p2870, p2871, p2872, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn389 : ¬ c3 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                intro h
                obtain ⟨p2873, p2874, p2875, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn390 : ¬ c4 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                intro h
                obtain ⟨p2876, p2877, p2878, p2879, p2880, p2881, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn387 hn388 hn389 hn390]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
              have hn391 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := by
                intro h
                obtain ⟨p2882, p2883, p2884, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy392 : c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := c2_intro (node (node p2640 (node p2641 p2641)) p2641) (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) p2641 p2645 (node p2774 (node p2775 (node (node p2776 (node v2 v2)) v2)))
              rw [op_c2 hn391 hy392]
              show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))))
              rfl
            · by_cases hm393 : c3 v2 v3
              · obtain ⟨p2890, p2891, p2892, ea393, eb393⟩ := c3_elim hm393
                have e393_0 : (node (node p2890 (node p2891 p2891)) p2891) = v2 := by grind
                subst e393_0
                have e393_1 : (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node p2891 (node (node p2892 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891))) (node (node p2890 (node p2891 p2891)) p2891)))) = v3 := by grind
                subst e393_1
                rw [op_c3 hm347 hm370 hm393]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn394 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2915, p2916, p2917, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn395 : ¬ c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2918, p2919, p2920, p2921, p2922, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn396 : ¬ c3 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2923, p2924, p2925, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn397 : ¬ c4 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2926, p2927, p2928, p2929, p2930, p2931, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn394 hn395 hn396 hn397]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn398 : ¬ c1 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2932, p2933, p2934, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn399 : ¬ c2 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2935, p2936, p2937, p2938, p2939, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn400 : ¬ c3 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2940, p2941, p2942, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn401 : ¬ c4 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2943, p2944, p2945, p2946, p2947, p2948, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn398 hn399 hn400 hn401]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn402 : ¬ c1 (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2949, p2950, p2951, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn403 : ¬ c2 (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2952, p2953, p2954, p2955, p2956, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn404 : ¬ c3 (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2957, p2958, p2959, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn405 : ¬ c4 (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                  intro h
                  obtain ⟨p2960, p2961, p2962, p2963, p2964, p2965, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn402 hn403 hn404 hn405]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn406 : ¬ c1 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2966, p2967, p2968, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn407 : ¬ c2 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2969, p2970, p2971, p2972, p2973, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn408 : ¬ c3 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2974, p2975, p2976, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn409 : ¬ c4 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                  intro h
                  obtain ⟨p2977, p2978, p2979, p2980, p2981, p2982, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn406 hn407 hn408 hn409]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn410 : ¬ c1 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                  intro h
                  obtain ⟨p2983, p2984, p2985, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn411 : ¬ c2 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                  intro h
                  obtain ⟨p2986, p2987, p2988, p2989, p2990, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn412 : ¬ c3 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                  intro h
                  obtain ⟨p2991, p2992, p2993, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn413 : ¬ c4 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                  intro h
                  obtain ⟨p2994, p2995, p2996, p2997, p2998, p2999, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn410 hn411 hn412 hn413]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                have hn414 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := by
                  intro h
                  obtain ⟨p3000, p3001, p3002, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy415 : c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891)) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := c2_intro (node (node p2640 (node p2641 p2641)) p2641) (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) p2641 p2645 (node (node (node p2890 (node p2891 p2891)) p2891) (node (node p2890 (node p2891 p2891)) p2891))
                rw [op_c2 hn414 hy415]
                show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))))
                rfl
              · by_cases hm416 : c4 v2 v3
                · obtain ⟨p3008, p3009, p3010, p3011, p3012, p3013, ea416, eb416⟩ := c4_elim hm416
                  have e416_0 : (node (node p3008 (node p3009 p3009)) p3009) = v2 := by grind
                  subst e416_0
                  have e416_1 : (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node p3009 (node (node p3013 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node (node p3008 (node p3009 p3009)) p3009)))) = v3 := by grind
                  subst e416_1
                  rw [op_c4 hm347 hm370 hm393 hm416]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn417 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3042, p3043, p3044, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn418 : ¬ c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3045, p3046, p3047, p3048, p3049, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn419 : ¬ c3 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3050, p3051, p3052, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn420 : ¬ c4 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3053, p3054, p3055, p3056, p3057, p3058, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn417 hn418 hn419 hn420]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn421 : ¬ c1 (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3059, p3060, p3061, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn422 : ¬ c2 (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3062, p3063, p3064, p3065, p3066, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn423 : ¬ c3 (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3067, p3068, p3069, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn424 : ¬ c4 (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3070, p3071, p3072, p3073, p3074, p3075, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn421 hn422 hn423 hn424]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn425 : ¬ c1 (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3076, p3077, p3078, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn426 : ¬ c2 (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3079, p3080, p3081, p3082, p3083, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn427 : ¬ c3 (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3084, p3085, p3086, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn428 : ¬ c4 (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3087, p3088, p3089, p3090, p3091, p3092, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn425 hn426 hn427 hn428]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn429 : ¬ c1 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3093, p3094, p3095, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn430 : ¬ c2 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3096, p3097, p3098, p3099, p3100, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn431 : ¬ c3 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3101, p3102, p3103, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn432 : ¬ c4 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3104, p3105, p3106, p3107, p3108, p3109, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn429 hn430 hn431 hn432]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn433 : ¬ c1 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3110, p3111, p3112, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn434 : ¬ c2 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3113, p3114, p3115, p3116, p3117, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn435 : ¬ c3 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3118, p3119, p3120, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn436 : ¬ c4 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3121, p3122, p3123, p3124, p3125, p3126, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn433 hn434 hn435 hn436]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn437 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := by
                    intro h
                    obtain ⟨p3127, p3128, p3129, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy438 : c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009))) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := c2_intro (node (node p2640 (node p2641 p2641)) p2641) (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) p2641 p2645 (node (node p3010 (node (node (node p3008 (node p3009 p3009)) p3009) (node (node p3008 (node p3009 p3009)) p3009))) (node p3011 (node (node p3012 (node p3009 p3009)) p3009)))
                  rw [op_c2 hn437 hy438]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))))
                  rfl
                · rw [op_free hm347 hm370 hm393 hm416]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node v2 v3) (op (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn439 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3135, p3136, p3137, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn440 : ¬ c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3138, p3139, p3140, p3141, p3142, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn441 : ¬ c3 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3143, p3144, p3145, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn442 : ¬ c4 (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3146, p3147, p3148, p3149, p3150, p3151, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn439 hn440 hn441 hn442]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (op (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn443 : ¬ c1 (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3152, p3153, p3154, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn444 : ¬ c2 (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3155, p3156, p3157, p3158, p3159, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn445 : ¬ c3 (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3160, p3161, p3162, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn446 : ¬ c4 (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3163, p3164, p3165, p3166, p3167, p3168, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn443 hn444 hn445 hn446]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (op (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn447 : ¬ c1 (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3169, p3170, p3171, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn448 : ¬ c2 (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3172, p3173, p3174, p3175, p3176, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn449 : ¬ c3 (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3177, p3178, p3179, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn450 : ¬ c4 (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641) := by
                    intro h
                    obtain ⟨p3180, p3181, p3182, p3183, p3184, p3185, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn447 hn448 hn449 hn450]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (op (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn451 : ¬ c1 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3186, p3187, p3188, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn452 : ¬ c2 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3189, p3190, p3191, p3192, p3193, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn453 : ¬ c3 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3194, p3195, p3196, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn454 : ¬ c4 (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)) := by
                    intro h
                    obtain ⟨p3197, p3198, p3199, p3200, p3201, p3202, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn451 hn452 hn453 hn454]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (op (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn455 : ¬ c1 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3203, p3204, p3205, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn456 : ¬ c2 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3206, p3207, p3208, p3209, p3210, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn457 : ¬ c3 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3211, p3212, p3213, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn458 : ¬ c4 (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))) := by
                    intro h
                    obtain ⟨p3214, p3215, p3216, p3217, p3218, p3219, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn455 hn456 hn457 hn458]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (op (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))))
                  have hn459 : ¬ c1 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := by
                    intro h
                    obtain ⟨p3220, p3221, p3222, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy460 : c2 (node (node p2640 (node p2641 p2641)) p2641) (node (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node (node (node v2 v3) (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) := c2_intro (node (node p2640 (node p2641 p2641)) p2641) (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) p2641 p2645 (node v2 v3)
                  rw [op_c2 hn459 hy460]
                  show (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641)))) = (node (node (node p2642 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node p2643 (node (node p2644 (node p2641 p2641)) p2641))) (node p2641 (node (node p2645 (node (node (node p2640 (node p2641 p2641)) p2641) (node (node p2640 (node p2641 p2641)) p2641))) (node (node p2640 (node p2641 p2641)) p2641))))
                  rfl
        · rw [op_free hm1 hm116 hm231 hm346]
          show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (op v2 v3) (op v1 v1)) v1))))
          by_cases hm461 : c1 v2 v3
          · obtain ⟨p3228, p3229, p3230, ea461, eb461⟩ := c1_elim hm461
            have e461_0 : (node p3229 (node (node v2 p3229) (node (node p3230 (node v2 v2)) v2))) = v3 := by grind
            subst e461_0
            have e461_1 : v2 = p3228 := by grind
            subst e461_1
            rw [op_c1 hm461]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (op p3229 (op v1 v1)) v1))))
            have hn462 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p3251, p3252, p3253, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn463 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p3254, p3255, p3256, p3257, p3258, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn464 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p3259, p3260, p3261, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn465 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p3262, p3263, p3264, p3265, p3266, p3267, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn462 hn463 hn464 hn465]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (op p3229 (node v1 v1)) v1))))
            have hn466 : ¬ c1 p3229 (node v1 v1) := by
              intro h
              obtain ⟨p3268, p3269, p3270, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn467 : ¬ c2 p3229 (node v1 v1) := by
              intro h
              obtain ⟨p3271, p3272, p3273, p3274, p3275, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn468 : ¬ c3 p3229 (node v1 v1) := by
              intro h
              obtain ⟨p3276, p3277, p3278, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn469 : ¬ c4 p3229 (node v1 v1) := by
              intro h
              obtain ⟨p3279, p3280, p3281, p3282, p3283, p3284, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn466 hn467 hn468 hn469]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (node p3229 (node v1 v1)) v1))))
            have hn470 : ¬ c1 (node p3229 (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3285, p3286, p3287, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn471 : ¬ c2 (node p3229 (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3288, p3289, p3290, p3291, p3292, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn472 : ¬ c3 (node p3229 (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3293, p3294, p3295, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn473 : ¬ c4 (node p3229 (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3296, p3297, p3298, p3299, p3300, p3301, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn470 hn471 hn472 hn473]
            show v0 = (op v1 (op v0 (op (node v1 v0) (node (node p3229 (node v1 v1)) v1))))
            have hn474 : ¬ c1 (node v1 v0) (node (node p3229 (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3302, p3303, p3304, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn475 : ¬ c2 (node v1 v0) (node (node p3229 (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3305, p3306, p3307, p3308, p3309, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn476 : ¬ c3 (node v1 v0) (node (node p3229 (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3310, p3311, p3312, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn477 : ¬ c4 (node v1 v0) (node (node p3229 (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3313, p3314, p3315, p3316, p3317, p3318, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn474 hn475 hn476 hn477]
            show v0 = (op v1 (op v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1))))
            have hn478 : ¬ c1 v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3319, p3320, p3321, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn479 : ¬ c2 v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3322, p3323, p3324, p3325, p3326, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn480 : ¬ c3 v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3327, p3328, p3329, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn481 : ¬ c4 v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3330, p3331, p3332, p3333, p3334, p3335, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn478 hn479 hn480 hn481]
            show v0 = (op v1 (node v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1))))
            have hy482 : c1 v1 (node v0 (node (node v1 v0) (node (node p3229 (node v1 v1)) v1))) := c1_intro v1 v0 p3229
            rw [op_c1 hy482]
            show v0 = v0
            rfl
          · by_cases hm483 : c2 v2 v3
            · obtain ⟨p3339, p3340, p3341, p3342, p3343, ea483, eb483⟩ := c2_elim hm483
              have e483_0 : (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node p3340 (node (node p3343 (node v2 v2)) v2))) = v3 := by grind
              subst e483_0
              have e483_1 : v2 = p3339 := by grind
              subst e483_1
              rw [op_c2 hm461 hm483]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (op v1 v1)) v1))))
              have hn484 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p3369, p3370, p3371, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn485 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p3372, p3373, p3374, p3375, p3376, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn486 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p3377, p3378, p3379, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn487 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p3380, p3381, p3382, p3383, p3384, p3385, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn484 hn485 hn486 hn487]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn488 : ¬ c1 (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3386, p3387, p3388, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn489 : ¬ c2 (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3389, p3390, p3391, p3392, p3393, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn490 : ¬ c3 (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3394, p3395, p3396, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn491 : ¬ c4 (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p3397, p3398, p3399, p3400, p3401, p3402, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn488 hn489 hn490 hn491]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn492 : ¬ c1 (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3403, p3404, p3405, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn493 : ¬ c2 (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3406, p3407, p3408, p3409, p3410, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn494 : ¬ c3 (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3411, p3412, p3413, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn495 : ¬ c4 (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3414, p3415, p3416, p3417, p3418, p3419, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn492 hn493 hn494 hn495]
              show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn496 : ¬ c1 (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3420, p3421, p3422, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn497 : ¬ c2 (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3423, p3424, p3425, p3426, p3427, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn498 : ¬ c3 (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3428, p3429, p3430, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn499 : ¬ c4 (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3431, p3432, p3433, p3434, p3435, p3436, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn496 hn497 hn498 hn499]
              show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn500 : ¬ c1 v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3437, p3438, p3439, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn501 : ¬ c2 v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3440, p3441, p3442, p3443, p3444, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn502 : ¬ c3 v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3445, p3446, p3447, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn503 : ¬ c4 v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3448, p3449, p3450, p3451, p3452, p3453, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn500 hn501 hn502 hn503]
              show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hy504 : c1 v1 (node v0 (node (node v1 v0) (node (node (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2))) (node v1 v1)) v1))) := c1_intro v1 v0 (node p3340 (node p3341 (node (node p3342 (node v2 v2)) v2)))
              rw [op_c1 hy504]
              show v0 = v0
              rfl
            · by_cases hm505 : c3 v2 v3
              · obtain ⟨p3457, p3458, p3459, ea505, eb505⟩ := c3_elim hm505
                have e505_0 : (node (node p3457 (node p3458 p3458)) p3458) = v2 := by grind
                subst e505_0
                have e505_1 : (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node p3458 (node (node p3459 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458))) (node (node p3457 (node p3458 p3458)) p3458)))) = v3 := by grind
                subst e505_1
                rw [op_c3 hm461 hm483 hm505]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (op v1 v1)) v1))))
                have hn506 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p3488, p3489, p3490, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn507 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p3491, p3492, p3493, p3494, p3495, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn508 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p3496, p3497, p3498, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn509 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p3499, p3500, p3501, p3502, p3503, p3504, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn506 hn507 hn508 hn509]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))))
                have hn510 : ¬ c1 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3505, p3506, p3507, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn511 : ¬ c2 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3508, p3509, p3510, p3511, p3512, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn512 : ¬ c3 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3513, p3514, p3515, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn513 : ¬ c4 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1) := by
                  intro h
                  obtain ⟨p3516, p3517, p3518, p3519, p3520, p3521, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn510 hn511 hn512 hn513]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))))
                have hn514 : ¬ c1 (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3522, p3523, p3524, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn515 : ¬ c2 (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3525, p3526, p3527, p3528, p3529, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn516 : ¬ c3 (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3530, p3531, p3532, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn517 : ¬ c4 (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3533, p3534, p3535, p3536, p3537, p3538, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn514 hn515 hn516 hn517]
                show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))))
                have hn518 : ¬ c1 (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3539, p3540, p3541, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn519 : ¬ c2 (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3542, p3543, p3544, p3545, p3546, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn520 : ¬ c3 (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3547, p3548, p3549, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn521 : ¬ c4 (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3550, p3551, p3552, p3553, p3554, p3555, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn518 hn519 hn520 hn521]
                show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))))
                have hn522 : ¬ c1 v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3556, p3557, p3558, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn523 : ¬ c2 v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3559, p3560, p3561, p3562, p3563, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn524 : ¬ c3 v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3564, p3565, p3566, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn525 : ¬ c4 v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3567, p3568, p3569, p3570, p3571, p3572, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn522 hn523 hn524 hn525]
                show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))))
                have hy526 : c1 v1 (node v0 (node (node v1 v0) (node (node (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458)) (node v1 v1)) v1))) := c1_intro v1 v0 (node (node (node p3457 (node p3458 p3458)) p3458) (node (node p3457 (node p3458 p3458)) p3458))
                rw [op_c1 hy526]
                show v0 = v0
                rfl
              · by_cases hm527 : c4 v2 v3
                · obtain ⟨p3576, p3577, p3578, p3579, p3580, p3581, ea527, eb527⟩ := c4_elim hm527
                  have e527_0 : (node (node p3576 (node p3577 p3577)) p3577) = v2 := by grind
                  subst e527_0
                  have e527_1 : (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node p3577 (node (node p3581 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node (node p3576 (node p3577 p3577)) p3577)))) = v3 := by grind
                  subst e527_1
                  rw [op_c4 hm461 hm483 hm505 hm527]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (op v1 v1)) v1))))
                  have hn528 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p3616, p3617, p3618, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn529 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p3619, p3620, p3621, p3622, p3623, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn530 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p3624, p3625, p3626, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn531 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p3627, p3628, p3629, p3630, p3631, p3632, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn528 hn529 hn530 hn531]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))))
                  have hn532 : ¬ c1 (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3633, p3634, p3635, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn533 : ¬ c2 (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3636, p3637, p3638, p3639, p3640, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn534 : ¬ c3 (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3641, p3642, p3643, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn535 : ¬ c4 (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3644, p3645, p3646, p3647, p3648, p3649, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn532 hn533 hn534 hn535]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))))
                  have hn536 : ¬ c1 (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3650, p3651, p3652, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn537 : ¬ c2 (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3653, p3654, p3655, p3656, p3657, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn538 : ¬ c3 (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3658, p3659, p3660, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn539 : ¬ c4 (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3661, p3662, p3663, p3664, p3665, p3666, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn536 hn537 hn538 hn539]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))))
                  have hn540 : ¬ c1 (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3667, p3668, p3669, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn541 : ¬ c2 (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3670, p3671, p3672, p3673, p3674, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn542 : ¬ c3 (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3675, p3676, p3677, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn543 : ¬ c4 (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3678, p3679, p3680, p3681, p3682, p3683, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn540 hn541 hn542 hn543]
                  show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))))
                  have hn544 : ¬ c1 v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3684, p3685, p3686, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn545 : ¬ c2 v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3687, p3688, p3689, p3690, p3691, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn546 : ¬ c3 v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3692, p3693, p3694, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn547 : ¬ c4 v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3695, p3696, p3697, p3698, p3699, p3700, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn544 hn545 hn546 hn547]
                  show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))))
                  have hy548 : c1 v1 (node v0 (node (node v1 v0) (node (node (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577))) (node v1 v1)) v1))) := c1_intro v1 v0 (node (node p3578 (node (node (node p3576 (node p3577 p3577)) p3577) (node (node p3576 (node p3577 p3577)) p3577))) (node p3579 (node (node p3580 (node p3577 p3577)) p3577)))
                  rw [op_c1 hy548]
                  show v0 = v0
                  rfl
                · rw [op_free hm461 hm483 hm505 hm527]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node v2 v3) (op v1 v1)) v1))))
                  have hn549 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p3704, p3705, p3706, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn550 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p3707, p3708, p3709, p3710, p3711, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn551 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p3712, p3713, p3714, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn552 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p3715, p3716, p3717, p3718, p3719, p3720, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn549 hn550 hn551 hn552]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node v2 v3) (node v1 v1)) v1))))
                  have hn553 : ¬ c1 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3721, p3722, p3723, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn554 : ¬ c2 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3724, p3725, p3726, p3727, p3728, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn555 : ¬ c3 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3729, p3730, p3731, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn556 : ¬ c4 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3732, p3733, p3734, p3735, p3736, p3737, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn553 hn554 hn555 hn556]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node v2 v3) (node v1 v1)) v1))))
                  have hn557 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3738, p3739, p3740, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn558 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3741, p3742, p3743, p3744, p3745, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn559 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3746, p3747, p3748, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn560 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3749, p3750, p3751, p3752, p3753, p3754, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn557 hn558 hn559 hn560]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn561 : ¬ c1 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3755, p3756, p3757, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn562 : ¬ c2 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3758, p3759, p3760, p3761, p3762, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn563 : ¬ c3 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3763, p3764, p3765, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn564 : ¬ c4 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3766, p3767, p3768, p3769, p3770, p3771, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn561 hn562 hn563 hn564]
                  show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn565 : ¬ c1 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3772, p3773, p3774, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn566 : ¬ c2 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3775, p3776, p3777, p3778, p3779, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn567 : ¬ c3 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3780, p3781, p3782, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn568 : ¬ c4 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3783, p3784, p3785, p3786, p3787, p3788, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn565 hn566 hn567 hn568]
                  show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hy569 : c1 v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))) := c1_intro v1 v0 (node v2 v3)
                  rw [op_c1 hy569]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A487b2859d6

#print axioms MDLab.TermModel.A487b2859d6.law
