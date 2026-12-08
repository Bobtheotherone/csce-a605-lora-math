/-!
# A term model for  x = (((y*((z*z)*y))*((x*y)*x))*y)*y  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A65f0fc340a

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

/-- rule 1:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) * X0  ->  (node (node (node X0 (node (node X4 X4) X0)) X5) X0) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (r (l (l (r (l a))))), (l (l (r (l (l (r (r (l a)))))))), (r (l (r (r (l a))))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 X4 X5 : Tr) : c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) * X0  ->  (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (l (r (l (r (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (r (l (l (r (l a))))), (l (l (r (l (l (r (r (l a)))))))), (l (r (l (r (r (l a)))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 X5 : Tr) : c2 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) * X0  ->  (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (r (r (l (l (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (l (r (l (l (r (l a)))))), (r (r (l (l (r (l a)))))), (l (l (r (l (l (r (r (l a)))))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 : Tr) : c3 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) X0 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) * X0  ->  (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (l (r (l a))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (r (l a))), (l (l (r (l (l (r (r (l a)))))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) X0 := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) * X0  ->  X2 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (l (l (r (l a)))) (l (l (l a)))) (l (l (r (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) X0 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))) else if c2 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (l (r (l (r (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) else if c3 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (r (r (l (l (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))))) (l (l (l a)))) else if c4 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))) else if c5 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (l (r (l (r (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (r (r (l (l (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))))) (l (l (l a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 (op (op v2 v2) v1)) (op (op v0 v1) v0)) v1) v1) := by
  have hn1 : ¬ c1 v2 v2 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v2 v2 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, p1010, p1011, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v2 v2 := by
    intro h
    obtain ⟨p1012, p1013, p1014, p1015, p1016, p1017, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v2 v2 := by
    intro h
    obtain ⟨p1018, p1019, p1020, p1021, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v2 v2 := by
    intro h
    obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5]
  show v0 = (op (op (op (op v1 (op (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  have hn6 : ¬ c1 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1025, p1026, p1027, p1028, p1029, p1030, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn7 : ¬ c2 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1031, p1032, p1033, p1034, p1035, p1036, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c3 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1037, p1038, p1039, p1040, p1041, p1042, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c4 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1043, p1044, p1045, p1046, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn10 : ¬ c5 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1047, p1048, p1049, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn6 hn7 hn8 hn9 hn10]
  show v0 = (op (op (op (op v1 (node (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  have hn11 : ¬ c1 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1050, p1051, p1052, p1053, p1054, p1055, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c2 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1056, p1057, p1058, p1059, p1060, p1061, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn13 : ¬ c3 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1062, p1063, p1064, p1065, p1066, p1067, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c4 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c5 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn11 hn12 hn13 hn14 hn15]
  show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  by_cases hm16 : c1 v0 v1
  · obtain ⟨p1075, p1076, p1077, p1078, p1079, p1080, ea16, eb16⟩ := c1_elim hm16
    have e16_0 : (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = v0 := by grind
    subst e16_0
    have e16_1 : v1 = p1075 := by grind
    subst e16_1
    rw [op_c1 hm16]
    show (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1) v1)
    have hn17 : ¬ c1 (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) := by
      intro h
      obtain ⟨p1087, p1088, p1089, p1090, p1091, p1092, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn18 : ¬ c2 (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) := by
      intro h
      obtain ⟨p1093, p1094, p1095, p1096, p1097, p1098, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c3 (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) := by
      intro h
      obtain ⟨p1099, p1100, p1101, p1102, p1103, p1104, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn20 : ¬ c4 (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) := by
      intro h
      obtain ⟨p1105, p1106, p1107, p1108, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn21 : ¬ c5 (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) := by
      intro h
      obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn17 hn18 hn19 hn20 hn21]
    show (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1) v1)
    have hn22 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)) := by
      intro h
      obtain ⟨p1112, p1113, p1114, p1115, p1116, p1117, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn23 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)) := by
      intro h
      obtain ⟨p1118, p1119, p1120, p1121, p1122, p1123, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn24 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)) := by
      intro h
      obtain ⟨p1124, p1125, p1126, p1127, p1128, p1129, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn25 : ¬ c4 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)) := by
      intro h
      obtain ⟨p1130, p1131, p1132, p1133, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn26 : ¬ c5 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)) := by
      intro h
      obtain ⟨p1134, p1135, p1136, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn22 hn23 hn24 hn25 hn26]
    show (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1) v1)
    have hn27 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1137, p1138, p1139, p1140, p1141, p1142, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn28 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1143, p1144, p1145, p1146, p1147, p1148, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn29 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1149, p1150, p1151, p1152, p1153, p1154, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn30 : ¬ c4 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn31 : ¬ c5 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1159, p1160, p1161, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn27 hn28 hn29 hn30 hn31]
    show (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1) v1)
    have hy32 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1) (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1))) v1) v1 := c1_intro v1 v2 p1079 p1080 p1076 (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))
    rw [op_c1 hy32]
    show (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1) = (node (node (node v1 (node (node p1076 p1076) v1)) (node (node (node (node v1 (node (node p1077 p1077) v1)) p1078) v1) (node (node (node v1 (node (node p1079 p1079) v1)) p1080) v1))) v1)
    rfl
  · have hn33 : ¬ c2 v0 v1 := by
      intro h
      obtain ⟨p1168, p1169, p1170, p1171, p1172, p1173, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro v1 p1169 p1170 p1171 p1172 (node p1173 (node (node (node v1 (node (node p1170 p1170) v1)) p1171) v1))
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn34 : ¬ c3 v0 v1 := by
      intro h
      obtain ⟨p1180, p1181, p1182, p1183, p1184, p1185, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro v1 p1181 p1182 (node p1183 p1184) p1185 (node p1184 (node (node (node v1 (node (node p1182 p1182) v1)) (node p1183 p1184)) v1))
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm35 : c4 v0 v1
    · obtain ⟨p1192, p1193, p1194, p1195, ea35, eb35⟩ := c4_elim hm35
      have e35_0 : (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = v0 := by grind
      subst e35_0
      have e35_1 : v1 = p1192 := by grind
      subst e35_1
      rw [op_c4 hm16 hn33 hn34 hm35]
      show (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1) v1)
      have hn36 : ¬ c1 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) := by
        intro h
        obtain ⟨p1206, p1207, p1208, p1209, p1210, p1211, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn37 : ¬ c2 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) := by
        intro h
        obtain ⟨p1212, p1213, p1214, p1215, p1216, p1217, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn38 : ¬ c3 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) := by
        intro h
        obtain ⟨p1218, p1219, p1220, p1221, p1222, p1223, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c4 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) := by
        intro h
        obtain ⟨p1224, p1225, p1226, p1227, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c5 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) := by
        intro h
        obtain ⟨p1228, p1229, p1230, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn36 hn37 hn38 hn39 hn40]
      show (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1) v1)
      have hn41 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)) := by
        intro h
        obtain ⟨p1231, p1232, p1233, p1234, p1235, p1236, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)) := by
        intro h
        obtain ⟨p1237, p1238, p1239, p1240, p1241, p1242, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)) := by
        intro h
        obtain ⟨p1243, p1244, p1245, p1246, p1247, p1248, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c4 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)) := by
        intro h
        obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c5 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)) := by
        intro h
        obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn41 hn42 hn43 hn44 hn45]
      show (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1) v1)
      have hn46 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1256, p1257, p1258, p1259, p1260, p1261, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1262, p1263, p1264, p1265, p1266, p1267, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1268, p1269, p1270, p1271, p1272, p1273, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c4 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1274, p1275, p1276, p1277, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c5 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1278, p1279, p1280, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn46 hn47 hn48 hn49 hn50]
      show (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1) v1)
      have hy51 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1) (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1))) v1) v1 := c1_intro v1 v2 p1195 (node (node p1194 v1) p1194) p1193 (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))
      rw [op_c1 hy51]
      show (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1) = (node (node (node v1 (node (node p1193 p1193) v1)) (node p1194 (node (node (node v1 (node (node p1195 p1195) v1)) (node (node p1194 v1) p1194)) v1))) v1)
      rfl
    · by_cases hm52 : c5 v0 v1
      · obtain ⟨p1287, p1288, p1289, ea52, eb52⟩ := c5_elim hm52
        have e52_0 : (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = v0 := by grind
        subst e52_0
        have e52_1 : v1 = p1287 := by grind
        subst e52_1
        rw [op_c5 hm16 hn33 hn34 hm35 hm52]
        show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1)
        have hn53 : ¬ c1 p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) := by
          intro h
          obtain ⟨p1303, p1304, p1305, p1306, p1307, p1308, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c2 p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) := by
          intro h
          obtain ⟨p1309, p1310, p1311, p1312, p1313, p1314, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c3 p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) := by
          intro h
          obtain ⟨p1315, p1316, p1317, p1318, p1319, p1320, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c4 p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) := by
          intro h
          obtain ⟨p1321, p1322, p1323, p1324, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c5 p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) := by
          intro h
          obtain ⟨p1325, p1326, p1327, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn53 hn54 hn55 hn56 hn57]
        show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1)
        have hn58 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)) := by
          intro h
          obtain ⟨p1328, p1329, p1330, p1331, p1332, p1333, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)) := by
          intro h
          obtain ⟨p1334, p1335, p1336, p1337, p1338, p1339, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)) := by
          intro h
          obtain ⟨p1340, p1341, p1342, p1343, p1344, p1345, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn61 : ¬ c4 (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)) := by
          intro h
          obtain ⟨p1346, p1347, p1348, p1349, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c5 (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)) := by
          intro h
          obtain ⟨p1350, p1351, p1352, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn58 hn59 hn60 hn61 hn62]
        show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1)
        have hn63 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1 := by
          intro h
          obtain ⟨p1353, p1354, p1355, p1356, p1357, p1358, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1 := by
          intro h
          obtain ⟨p1359, p1360, p1361, p1362, p1363, p1364, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1 := by
          intro h
          obtain ⟨p1365, p1366, p1367, p1368, p1369, p1370, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c4 (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1 := by
          intro h
          obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c5 (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1 := by
          intro h
          obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn63 hn64 hn65 hn66 hn67]
        show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1)
        by_cases hm68 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1
        · obtain ⟨p1378, p1379, p1380, p1381, p1382, p1383, ea68, eb68⟩ := c1_elim hm68
          have e68_0 : (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1) = p1289 := by grind
          subst e68_0
          have e68_1 : v1 = p1378 := by grind
          subst e68_1
          have e68_2 : v2 = p1379 := by grind
          subst e68_2
          have e68_3 : p1288 = p1382 := by grind
          subst e68_3
          have e68_4 : (node (node (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1) v1) (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1)) = p1383 := by grind
          subst e68_4
          rw [op_c1 hm68]
          show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1) v1) (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1))) v1) = (node (node (node v1 (node (node p1288 p1288) v1)) (node (node (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1) v1) (node (node (node v1 (node (node p1380 p1380) v1)) p1381) v1))) v1)
          rfl
        · have hn69 : ¬ c2 (node (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1 := by
            intro h
            obtain ⟨p1400, p1401, p1402, p1403, p1404, p1405, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro v1 v2 p1402 p1403 p1288 (node (node (node (node (node v1 (node (node p1402 p1402) v1)) p1403) v1) v1) (node (node (node v1 (node (node p1402 p1402) v1)) p1403) v1))
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c3 (node (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1 := by
            intro h
            obtain ⟨p1422, p1423, p1424, p1425, p1426, p1427, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy71 : c4 (node (node (node v1 (node (node v2 v2) v1)) (node p1289 (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1))) v1) v1 := c4_intro v1 v2 p1289 p1288
          rw [op_c4 hm68 hn69 hn70 hy71]
          show (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1) = (node (node (node v1 (node (node p1288 p1288) v1)) (node (node p1289 v1) p1289)) v1)
          rfl
      · rw [op_free hm16 hn33 hn34 hm35 hm52]
        show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node v0 v1) v0)) v1) v1)
        have hn72 : ¬ c1 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1432, p1433, p1434, p1435, p1436, p1437, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c2 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1438, p1439, p1440, p1441, p1442, p1443, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c3 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1444, p1445, p1446, p1447, p1448, p1449, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c4 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1450, p1451, p1452, p1453, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c5 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn72 hn73 hn74 hn75 hn76]
        show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn77 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1457, p1458, p1459, p1460, p1461, p1462, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1463, p1464, p1465, p1466, p1467, p1468, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1469, p1470, p1471, p1472, p1473, p1474, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c4 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1475, p1476, p1477, p1478, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c5 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1479, p1480, p1481, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn77 hn78 hn79 hn80 hn81]
        show v0 = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn82 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1482, p1483, p1484, p1485, p1486, p1487, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1488, p1489, p1490, p1491, p1492, p1493, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1494, p1495, p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c4 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c5 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn82 hn83 hn84 hn85 hn86]
        show v0 = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn87 : ¬ c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1507, p1508, p1509, p1510, p1511, p1512, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c2 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1513, p1514, p1515, p1516, p1517, p1518, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c3 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1519, p1520, p1521, p1522, p1523, p1524, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c4 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1525, p1526, p1527, p1528, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy91 : c5 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := c5_intro v1 v2 v0
        rw [op_c5 hn87 hn88 hn89 hn90 hy91]
        show v0 = v0
        rfl

end MDLab.TermModel.A65f0fc340a

#print axioms MDLab.TermModel.A65f0fc340a.law
