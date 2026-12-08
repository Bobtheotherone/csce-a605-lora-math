/-!
# A term model for  x = (((y*((y*y)*z))*x)*(x*y))*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A520fb4c574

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

/-- rule 1:  (node (node (node X0 (node (node X0 X0) X1)) X2) (node X2 X0)) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (l a))) (l (l (l a)))) (r (r (l (l a)))))) (r (l a))) (node (r (l a)) (l (l (l a))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node (node X0 X0) X1)) X2) (node X2 X0)) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (r (l (l a)))), (r (l a)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 (node (node X0 X0) X1)) X2) (node X2 X0)) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X2)) X3) X4)) X3) * X0  ->  (node (node (node X0 (node (node X0 X0) X2)) X3) X4) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (l a))) (l (l (l a)))) (r (r (l (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (l a))) (l (l (l a)))) (r (r (l (l (r (l a)))))))) (r (l (r (l a))))) (r (r (l a))))) (r (l (r (l a))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X2)) X3) X4)) X3) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (r (l (l a)))), (r (r (l (l (r (l a)))))), (r (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X2)) X3) X4)) X3) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node X0 (node (node X0 X0) X1))) * (node X0 (node (node X0 X0) X1))  ->  (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l (l a)))))) (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) ∧ b = (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node X0 (node (node X0 X0) X1))) ∧ b = (node X0 (node (node X0 X0) X1)) :=
  ⟨(l (l (l (l a)))), (r (r (l (l (l a))))), (r (r (l (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node X0 (node (node X0 X0) X1))) (node X0 (node (node X0 X0) X1)) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3) X0)) * (node X0 (node (node X0 X0) X1))  ->  (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l (l a)))))) (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a))))) (node (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a)))) (l (l (l (l a)))))) ∧ b = (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3) X0)) ∧ b = (node X0 (node (node X0 X0) X1)) :=
  ⟨(l (l (l (l a)))), (r (r (l (l (l a))))), (r (r (l (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node (node X0 (node (node X0 X0) X1)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X2)) (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3)) (node (node (node (node X0 (node (node X0 X0) X1)) (node X0 (node (node X0 X0) X1))) X3) X0)) (node X0 (node (node X0 X0) X1)) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (node (node (l (l (l a))) (node (node (l (l (l a))) (l (l (l a)))) (r (r (l (l (r (l a)))))))) (r (l (r (l a))))) (r (r (l a)))) else if c3 a b then (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a)))) else if c4 a b then (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (l a))) (l (l (l a)))) (r (r (l (l (r (l a)))))))) (r (l (r (l a))))) (r (r (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a))))))) (node (l (l (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (l (l a)))))))) (r (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 (op (op v1 v1) v2)) v0) (op v0 v1)) v1) := by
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
    obtain ⟨p1003, p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op (op v1 (op (node v1 v1) v2)) v0) (op v0 v1)) v1)
  have hn5 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1019, p1020, p1021, p1022, p1023, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn7 : ¬ c3 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1024, p1025, p1026, p1027, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c4 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn5 hn6 hn7 hn8]
  show v0 = (op (op (op (op v1 (node (node v1 v1) v2)) v0) (op v0 v1)) v1)
  have hn9 : ¬ c1 v1 (node (node v1 v1) v2) := by
    intro h
    obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn10 : ¬ c2 v1 (node (node v1 v1) v2) := by
    intro h
    obtain ⟨p1035, p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn11 : ¬ c3 v1 (node (node v1 v1) v2) := by
    intro h
    obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c4 v1 (node (node v1 v1) v2) := by
    intro h
    obtain ⟨p1044, p1045, p1046, p1047, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn9 hn10 hn11 hn12]
  show v0 = (op (op (op (node v1 (node (node v1 v1) v2)) v0) (op v0 v1)) v1)
  have hn13 : ¬ c1 (node v1 (node (node v1 v1) v2)) v0 := by
    intro h
    obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c2 (node v1 (node (node v1 v1) v2)) v0 := by
    intro h
    obtain ⟨p1051, p1052, p1053, p1054, p1055, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c3 (node v1 (node (node v1 v1) v2)) v0 := by
    intro h
    obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn16 : ¬ c4 (node v1 (node (node v1 v1) v2)) v0 := by
    intro h
    obtain ⟨p1060, p1061, p1062, p1063, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn13 hn14 hn15 hn16]
  show v0 = (op (op (node (node v1 (node (node v1 v1) v2)) v0) (op v0 v1)) v1)
  by_cases hm17 : c1 v0 v1
  · obtain ⟨p1064, p1065, p1066, ea17, eb17⟩ := c1_elim hm17
    have e17_0 : (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1)) = v0 := by grind
    subst e17_0
    have e17_1 : v1 = p1064 := by grind
    subst e17_1
    rw [op_c1 hm17]
    show (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1)) = (op (op (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066) v1)
    have hn18 : ¬ c1 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066 := by
      intro h
      obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c2 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066 := by
      intro h
      obtain ⟨p1073, p1074, p1075, p1076, p1077, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn20 : ¬ c3 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066 := by
      intro h
      obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn21 : ¬ c4 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066 := by
      intro h
      obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn18 hn19 hn20 hn21]
    show (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1)) = (op (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066) v1)
    have hn22 : ¬ c1 (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066) v1 := by
      intro h
      obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy23 : c2 (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))) p1066) v1 := c2_intro v1 v2 p1065 p1066 (node p1066 v1)
    rw [op_c2 hn22 hy23]
    show (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1)) = (node (node (node v1 (node (node v1 v1) p1065)) p1066) (node p1066 v1))
    rfl
  · by_cases hm24 : c2 v0 v1
    · obtain ⟨p1094, p1095, p1096, p1097, p1098, ea24, eb24⟩ := c2_elim hm24
      have e24_0 : (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097) = v0 := by grind
      subst e24_0
      have e24_1 : v1 = p1094 := by grind
      subst e24_1
      rw [op_c2 hm17 hm24]
      show (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097) = (op (op (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) v1)
      have hn25 : ¬ c1 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098) := by
        intro h
        obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098) := by
        intro h
        obtain ⟨p1110, p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c3 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098) := by
        intro h
        obtain ⟨p1115, p1116, p1117, p1118, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c4 (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098) := by
        intro h
        obtain ⟨p1119, p1120, p1121, p1122, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn25 hn26 hn27 hn28]
      show (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097) = (op (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) v1)
      have hn29 : ¬ c1 (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) v1 := by
        intro h
        obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy30 : c2 (node (node (node v1 (node (node v1 v1) v2)) (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) v1 := c2_intro v1 v2 p1095 (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098) p1097
      rw [op_c2 hn29 hy30]
      show (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097) = (node (node (node v1 (node (node v1 v1) p1095)) (node (node (node v1 (node (node v1 v1) p1096)) p1097) p1098)) p1097)
      rfl
    · by_cases hm31 : c3 v0 v1
      · obtain ⟨p1131, p1132, p1133, p1134, ea31, eb31⟩ := c3_elim hm31
        have e31_0 : (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132))) = v0 := by grind
        subst e31_0
        have e31_1 : (node p1131 (node (node p1131 p1131) p1132)) = v1 := by grind
        subst e31_1
        rw [op_c3 hm17 hm24 hm31]
        show (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132))) = (op (op (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))
        have hn32 : ¬ c1 (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134) := by
          intro h
          obtain ⟨p1147, p1148, p1149, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134) := by
          intro h
          obtain ⟨p1150, p1151, p1152, p1153, p1154, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134) := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134) := by
          intro h
          obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35]
        show (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132))) = (op (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))
        have hn36 : ¬ c1 (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)) := by
          intro h
          obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy37 : c2 (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) v2)) (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)) := c2_intro (node p1131 (node (node p1131 p1131) p1132)) v2 p1133 (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134) (node p1131 (node (node p1131 p1131) p1132))
        rw [op_c2 hn36 hy37]
        show (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132))) = (node (node (node (node p1131 (node (node p1131 p1131) p1132)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1133)) (node (node (node p1131 (node (node p1131 p1131) p1132)) (node p1131 (node (node p1131 p1131) p1132))) p1134)) (node p1131 (node (node p1131 p1131) p1132)))
        rfl
      · by_cases hm38 : c4 v0 v1
        · obtain ⟨p1171, p1172, p1173, p1174, ea38, eb38⟩ := c4_elim hm38
          have e38_0 : (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171)) = v0 := by grind
          subst e38_0
          have e38_1 : (node p1171 (node (node p1171 p1171) p1172)) = v1 := by grind
          subst e38_1
          rw [op_c4 hm17 hm24 hm31 hm38]
          show (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171)) = (op (op (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node p1171 (node (node p1171 p1171) p1172)))
          have hn39 : ¬ c1 (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) := by
            intro h
            obtain ⟨p1191, p1192, p1193, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn40 : ¬ c2 (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) := by
            intro h
            obtain ⟨p1194, p1195, p1196, p1197, p1198, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn41 : ¬ c3 (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) := by
            intro h
            obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c4 (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) := by
            intro h
            obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn39 hn40 hn41 hn42]
          show (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171)) = (op (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node p1171 (node (node p1171 p1171) p1172)))
          have hn43 : ¬ c1 (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node p1171 (node (node p1171 p1171) p1172)) := by
            intro h
            obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy44 : c2 (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) v2)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node p1171 (node (node p1171 p1171) p1172)) := c2_intro (node p1171 (node (node p1171 p1171) p1172)) v2 p1173 (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171)
          rw [op_c2 hn43 hy44]
          show (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171)) = (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1173)) (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174)) (node (node (node (node p1171 (node (node p1171 p1171) p1172)) (node p1171 (node (node p1171 p1171) p1172))) p1174) p1171))
          rfl
        · rw [op_free hm17 hm24 hm31 hm38]
          show v0 = (op (op (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1)) v1)
          have hn45 : ¬ c1 (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1) := by
            intro h
            obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1) := by
            intro h
            obtain ⟨p1218, p1219, p1220, p1221, p1222, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1) := by
            intro h
            obtain ⟨p1223, p1224, p1225, p1226, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1) := by
            intro h
            obtain ⟨p1227, p1228, p1229, p1230, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48]
          show v0 = (op (node (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1)) v1)
          have hy49 : c1 (node (node (node v1 (node (node v1 v1) v2)) v0) (node v0 v1)) v1 := c1_intro v1 v2 v0
          rw [op_c1 hy49]
          show v0 = v0
          rfl

end MDLab.TermModel.A520fb4c574

#print axioms MDLab.TermModel.A520fb4c574.law
