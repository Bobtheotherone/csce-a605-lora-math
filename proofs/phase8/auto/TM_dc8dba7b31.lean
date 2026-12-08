/-!
# A term model for  x = ((y*((x*x)*z))*(y*(x*x)))*y  (6 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Adc8dba7b31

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

/-- rule 1:  (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) * (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)  ->  (node (node X0 X0) (node X0 X0)) -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (node (node (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (l (l (r a))))))) (l (l a))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))))) ∧ b = (node (node (node (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (l (l (r a))))))) (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1, a = (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) ∧ b = (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) :=
  ⟨(l (l a)), (r (r (l (l (r a))))), h.1, h.2⟩

theorem c1_intro (X0 X1 : Tr) : c1 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) * (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))))) ∧ b = (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) ∧ b = (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) :=
  ⟨(l (l (l a))), (l (l (l (r (l (r a)))))), h.1, h.2⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0)))  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (node (l a) (l a)) (r (r (l (l (r a))))))) (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (l a) (l a)))) (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))))) ∧ b = (node (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (node (l a) (l a)) (r (r (l (l (r a))))))) (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) :=
  ⟨(l a), (l (l (l (l (l (r a)))))), (r (l (l (l (r a))))), (r (r (l (l (r a))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) * (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0)))  ->  X2 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (node (l (l (r a))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (node (node (node (l a) (l a)) (r (l (r (l (r (l (r a)))))))) (node (l (l (r a))) (l (l (r a)))))) (node (l a) (l a)))) (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))))) ∧ b = (node (l (l (r a))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (node (node (node (l a) (l a)) (r (l (r (l (r (l (r a)))))))) (node (l (l (r a))) (l (l (r a)))))) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) ∧ b = (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) :=
  ⟨(l a), (l (l (r a))), (l (l (l (r (l (r a)))))), (r (l (r (l (r (l (r a))))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) * (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1)))  ->  X0 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))) (r (r (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (r (l a))))) (l (l (r (l (l (l a))))))) ∧ b = (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))) (r (r (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a)))))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) ∧ b = (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) :=
  ⟨(l (l (l (l (l a))))), (l (l (r (l (l (l a)))))), (r (r (l (l (l a))))), (r (r (l a))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) := by
  simp [c5, l, r]

/-- rule 6:  (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) * X0  ->  X1 -/
def c6 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (node (l (l a)) (node (l (l (r (l a)))) (l (l (r (l a))))))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) X0 := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) else if c2 a b then (l (l (l (r (l (r a)))))) else if c3 a b then (l (l (l (l (l (r a)))))) else if c4 a b then (l (l (l (r (l (r a)))))) else if c5 a b then (l (l (l (l (l a))))) else if c6 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (r (l (r a)))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (l (l (l (r a)))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (l (l (r (l (r a)))))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l (l (l (l (l a))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) v2)) (op v1 (op v0 v0))) v1) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1002, p1003, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1004, p1005, p1006, p1007, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v0 v0 := by
    intro h
    obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v0 v0 := by
    intro h
    obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c6 v0 v0 := by
    intro h
    obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5 hn6]
  show v0 = (op (op (op v1 (op (node v0 v0) v2)) (op v1 (node v0 v0))) v1)
  have hn7 : ¬ c1 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1019, p1020, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c2 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1021, p1022, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c3 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn10 : ¬ c4 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn11 : ¬ c5 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1031, p1032, p1033, p1034, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c6 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1035, p1036, p1037, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn7 hn8 hn9 hn10 hn11 hn12]
  show v0 = (op (op (op v1 (node (node v0 v0) v2)) (op v1 (node v0 v0))) v1)
  have hn13 : ¬ c1 v1 (node (node v0 v0) v2) := by
    intro h
    obtain ⟨p1038, p1039, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  by_cases hm14 : c2 v1 (node (node v0 v0) v2)
  · obtain ⟨p1040, p1041, ea14, eb14⟩ := c2_elim hm14
    have e14_0 : (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) = v1 := by grind
    subst e14_0
    have e14_1 : (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) = v2 := by grind
    subst e14_1
    have e14_2 : v0 = p1040 := by grind
    subst e14_2
    rw [op_c2 hn13 hm14]
    show v0 = (op (op p1041 (op (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))))
    have hn15 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1044, p1045, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1046, p1047, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn17 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn18 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1052, p1053, p1054, p1055, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn20 : ¬ c6 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0) := by
      intro h
      obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn15 hn16 hn17 hn18 hn19 hn20]
    show v0 = (op (op p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))))
    have hn21 : ¬ c1 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1063, p1064, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn22 : ¬ c2 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1065, p1066, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn23 : ¬ c3 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1067, p1068, p1069, p1070, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn24 : ¬ c4 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1071, p1072, p1073, p1074, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn25 : ¬ c5 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1075, p1076, p1077, p1078, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn26 : ¬ c6 p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0)) := by
      intro h
      obtain ⟨p1079, p1080, p1081, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn21 hn22 hn23 hn24 hn25 hn26]
    show v0 = (op (node p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))))
    have hn27 : ¬ c1 (node p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) := by
      intro h
      obtain ⟨p1082, p1083, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn28 : ¬ c2 (node p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) := by
      intro h
      obtain ⟨p1084, p1085, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn29 : ¬ c3 (node p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) := by
      intro h
      obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy30 : c4 (node p1041 (node (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node p1041 p1041) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node p1041 p1041))) := c4_intro p1041 (node (node v0 v0) (node v0 v0)) v0 v0
    rw [op_c4 hn27 hn28 hn29 hy30]
    show v0 = v0
    rfl
  · by_cases hm31 : c3 v1 (node (node v0 v0) v2)
    · obtain ⟨p1094, p1095, p1096, p1097, ea31, eb31⟩ := c3_elim hm31
      have e31_0 : (node (node p1094 p1094) p1097) = v0 := by grind
      subst e31_0
      have e31_1 : (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) = v1 := by grind
      subst e31_1
      have e31_2 : (node (node (node p1094 p1094) p1097) (node p1094 p1094)) = v2 := by grind
      subst e31_2
      have e31_3 : p1094 = p1095 := by grind
      subst e31_3
      have e31_4 : p1097 = p1096 := by grind
      subst e31_4
      rw [op_c3 hn13 hm14 hm31]
      show (node (node p1094 p1094) p1097) = (op (op p1094 (op (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))))
      have hn32 : ¬ c1 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1104, p1105, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c2 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1106, p1107, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1108, p1109, p1110, p1111, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn35 : ¬ c4 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn36 : ¬ c5 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn37 : ¬ c6 (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) := by
        intro h
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn32 hn33 hn34 hn35 hn36 hn37]
      show (node (node p1094 p1094) p1097) = (op (op p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))))
      have hn38 : ¬ c1 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1123, p1124, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c2 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1125, p1126, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c3 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1127, p1128, p1129, p1130, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c4 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c5 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1135, p1136, p1137, p1138, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c6 p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097))) := by
        intro h
        obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn38 hn39 hn40 hn41 hn42 hn43]
      show (node (node p1094 p1094) p1097) = (op (node p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))))
      have hn44 : ¬ c1 (node p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) := by
        intro h
        obtain ⟨p1142, p1143, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c2 (node p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) := by
        intro h
        obtain ⟨p1144, p1145, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c3 (node p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) := by
        intro h
        obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy47 : c4 (node p1094 (node (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)))) (node p1094 (node (node (node (node (node p1094 p1094) p1097) (node (node p1094 p1094) p1097)) (node (node (node p1094 p1094) p1097) (node p1094 p1094))) (node p1094 p1094))) := c4_intro p1094 p1094 (node (node p1094 p1094) p1097) p1097
      rw [op_c4 hn44 hn45 hn46 hy47]
      show (node (node p1094 p1094) p1097) = (node (node p1094 p1094) p1097)
      rfl
    · by_cases hm48 : c4 v1 (node (node v0 v0) v2)
      · obtain ⟨p1154, p1155, p1156, p1157, ea48, eb48⟩ := c4_elim hm48
        have e48_0 : (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) = v1 := by grind
        subst e48_0
        have e48_1 : (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154)) = v2 := by grind
        subst e48_1
        have e48_2 : (node v0 v0) = p1155 := by grind
        subst e48_2
        rw [op_c4 hn13 hm14 hm31 hm48]
        show v0 = (op (op p1156 (op (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))))
        have hn49 : ¬ c1 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1168, p1169, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c2 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1170, p1171, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c3 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1172, p1173, p1174, p1175, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c4 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1176, p1177, p1178, p1179, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c5 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1180, p1181, p1182, p1183, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c6 (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0) := by
          intro h
          obtain ⟨p1184, p1185, p1186, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn49 hn50 hn51 hn52 hn53 hn54]
        show v0 = (op (op p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))))
        have hn55 : ¬ c1 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1187, p1188, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c2 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1189, p1190, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c3 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c4 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1195, p1196, p1197, p1198, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c5 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c6 p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0)) := by
          intro h
          obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn55 hn56 hn57 hn58 hn59 hn60]
        show v0 = (op (node p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))))
        have hn61 : ¬ c1 (node p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) := by
          intro h
          obtain ⟨p1206, p1207, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c2 (node p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) := by
          intro h
          obtain ⟨p1208, p1209, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn63 : ¬ c3 (node p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) := by
          intro h
          obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy64 : c4 (node p1156 (node (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) (node v0 v0))) (node p1154 (node (node (node v0 v0) (node (node (node p1156 p1156) (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))) (node p1154 p1154))) (node p1156 p1156))) := c4_intro p1156 p1154 v0 (node (node (node p1154 p1154) p1157) (node (node v0 v0) (node v0 v0)))
        rw [op_c4 hn61 hn62 hn63 hy64]
        show v0 = v0
        rfl
      · by_cases hm65 : c5 v1 (node (node v0 v0) v2)
        · obtain ⟨p1218, p1219, p1220, p1221, ea65, eb65⟩ := c5_elim hm65
          have e65_0 : (node (node p1219 p1219) (node p1219 p1219)) = v0 := by grind
          subst e65_0
          have e65_1 : (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) = v1 := by grind
          subst e65_1
          have e65_2 : (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219)) = v2 := by grind
          subst e65_2
          have e65_3 : (node p1219 p1219) = p1218 := by grind
          subst e65_3
          have e65_4 : (node p1219 p1219) = p1220 := by grind
          subst e65_4
          rw [op_c5 hn13 hm14 hm31 hm48 hm65]
          show (node (node p1219 p1219) (node p1219 p1219)) = (op (op (node p1219 p1219) (op (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))))) (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219))
          have hn66 : ¬ c1 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1236, p1237, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c2 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1238, p1239, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c3 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1240, p1241, p1242, p1243, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c4 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1244, p1245, p1246, p1247, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c5 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1248, p1249, p1250, p1251, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c6 (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) := by
            intro h
            obtain ⟨p1252, p1253, p1254, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn66 hn67 hn68 hn69 hn70 hn71]
          show (node (node p1219 p1219) (node p1219 p1219)) = (op (op (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))))) (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219))
          have hn72 : ¬ c1 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1255, p1256, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn73 : ¬ c2 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1257, p1258, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c3 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1259, p1260, p1261, p1262, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c4 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1263, p1264, p1265, p1266, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn76 : ¬ c5 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1267, p1268, p1269, p1270, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn77 : ¬ c6 (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219)))) := by
            intro h
            obtain ⟨p1271, p1272, p1273, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn72 hn73 hn74 hn75 hn76 hn77]
          show (node (node p1219 p1219) (node p1219 p1219)) = (op (node (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))))) (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219))
          have hy78 : c1 (node (node p1219 p1219) (node (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))))) (node (node (node (node (node (node p1219 p1219) (node p1219 p1219)) (node (node p1219 p1219) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) (node p1219 p1219))) (node (node (node p1219 p1219) (node p1219 p1219)) p1221)) p1219) := c1_intro p1219 p1221
          rw [op_c1 hy78]
          show (node (node p1219 p1219) (node p1219 p1219)) = (node (node p1219 p1219) (node p1219 p1219))
          rfl
        · by_cases hm79 : c6 v1 (node (node v0 v0) v2)
          · obtain ⟨p1276, p1277, p1278, ea79, eb79⟩ := c6_elim hm79
            have e79_0 : (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) = v1 := by grind
            subst e79_0
            have e79_1 : (node (node v0 v0) v2) = p1276 := by grind
            subst e79_1
            rw [op_c6 hn13 hm14 hm31 hm48 hm65 hm79]
            show v0 = (op (op p1277 (op (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))))
            have hn80 : ¬ c1 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1296, p1297, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c2 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1298, p1299, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c3 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1300, p1301, p1302, p1303, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn83 : ¬ c4 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1304, p1305, p1306, p1307, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c5 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1308, p1309, p1310, p1311, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c6 (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0) := by
              intro h
              obtain ⟨p1312, p1313, p1314, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn80 hn81 hn82 hn83 hn84 hn85]
            show v0 = (op (op p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))))
            have hn86 : ¬ c1 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1315, p1316, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c2 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1317, p1318, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn88 : ¬ c3 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn89 : ¬ c4 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn90 : ¬ c5 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1327, p1328, p1329, p1330, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c6 p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0)) := by
              intro h
              obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn86 hn87 hn88 hn89 hn90 hn91]
            show v0 = (op (node p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))))
            have hn92 : ¬ c1 (node p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) := by
              intro h
              obtain ⟨p1334, p1335, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn93 : ¬ c2 (node p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) := by
              intro h
              obtain ⟨p1336, p1337, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy94 : c3 (node p1277 (node (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) (node v0 v0))) (node (node (node (node v0 v0) v2) (node (node p1277 p1277) p1278)) (node (node (node v0 v0) v2) (node p1277 p1277))) := c3_intro p1277 v0 v2 p1278
            rw [op_c3 hn92 hn93 hy94]
            show v0 = v0
            rfl
          · rw [op_free hn13 hm14 hm31 hm48 hm65 hm79]
            show v0 = (op (op (node v1 (node (node v0 v0) v2)) (op v1 (node v0 v0))) v1)
            have hn95 : ¬ c1 v1 (node v0 v0) := by
              intro h
              obtain ⟨p1342, p1343, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c2 v1 (node v0 v0) := by
              intro h
              obtain ⟨p1344, p1345, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c3 v1 (node v0 v0) := by
              intro h
              obtain ⟨p1346, p1347, p1348, p1349, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn98 : ¬ c4 v1 (node v0 v0) := by
              intro h
              obtain ⟨p1350, p1351, p1352, p1353, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c5 v1 (node v0 v0) := by
              intro h
              obtain ⟨p1354, p1355, p1356, p1357, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm100 : c6 v1 (node v0 v0)
            · obtain ⟨p1358, p1359, p1360, ea100, eb100⟩ := c6_elim hm100
              have e100_0 : (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) = v1 := by grind
              subst e100_0
              have e100_1 : (node v0 v0) = p1358 := by grind
              subst e100_1
              rw [op_c6 hn95 hn96 hn97 hn98 hn99 hm100]
              show v0 = (op (op (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))))
              have hn101 : ¬ c1 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1381, p1382, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn102 : ¬ c2 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1383, p1384, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn103 : ¬ c3 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn104 : ¬ c4 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1389, p1390, p1391, p1392, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn105 : ¬ c5 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1393, p1394, p1395, p1396, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn106 : ¬ c6 (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359 := by
                intro h
                obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn101 hn102 hn103 hn104 hn105 hn106]
              show v0 = (op (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))))
              have hn107 : ¬ c1 (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) := by
                intro h
                obtain ⟨p1400, p1401, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn108 : ¬ c2 (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) := by
                intro h
                obtain ⟨p1402, p1403, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn109 : ¬ c3 (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) := by
                intro h
                obtain ⟨p1404, p1405, p1406, p1407, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn110 : ¬ c4 (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) := by
                intro h
                obtain ⟨p1408, p1409, p1410, p1411, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy111 : c5 (node (node (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) (node (node v0 v0) v2)) p1359) (node (node (node v0 v0) (node (node p1359 p1359) p1360)) (node (node v0 v0) (node p1359 p1359))) := c5_intro v0 p1359 p1360 v2
              rw [op_c5 hn107 hn108 hn109 hn110 hy111]
              show v0 = v0
              rfl
            · rw [op_free hn95 hn96 hn97 hn98 hn99 hm100]
              show v0 = (op (op (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1)
              have hn112 : ¬ c1 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1416, p1417, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c2 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1418, p1419, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c3 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1420, p1421, p1422, p1423, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c4 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1424, p1425, p1426, p1427, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn116 : ¬ c5 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1428, p1429, p1430, p1431, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn117 : ¬ c6 (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0)) := by
                intro h
                obtain ⟨p1432, p1433, p1434, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn112 hn113 hn114 hn115 hn116 hn117]
              show v0 = (op (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1)
              have hn118 : ¬ c1 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := by
                intro h
                obtain ⟨p1435, p1436, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn119 : ¬ c2 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := by
                intro h
                obtain ⟨p1437, p1438, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn120 : ¬ c3 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := by
                intro h
                obtain ⟨p1439, p1440, p1441, p1442, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn121 : ¬ c4 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := by
                intro h
                obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn122 : ¬ c5 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := by
                intro h
                obtain ⟨p1447, p1448, p1449, p1450, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy123 : c6 (node (node v1 (node (node v0 v0) v2)) (node v1 (node v0 v0))) v1 := c6_intro v1 v0 v2
              rw [op_c6 hn118 hn119 hn120 hn121 hn122 hy123]
              show v0 = v0
              rfl

end MDLab.TermModel.Adc8dba7b31

#print axioms MDLab.TermModel.Adc8dba7b31.law
