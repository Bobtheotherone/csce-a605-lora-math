/-!
# A term model for  x = y*(y*((x*((z*y)*(x*x)))*y))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ac4f3498830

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

/-- rule 1:  X0 * (node X0 (node (node X1 (node (node X2 X0) (node X1 X1))) X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node a (node (node (l (l (r b))) (node (node (l (l (r (l (r b))))) a) (node (l (l (r b))) (l (l (r b)))))) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X0 (node (node X1 (node (node X2 X0) (node X1 X1))) X0)) :=
  ⟨a, (l (l (r b))), (l (l (r (l (r b))))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node X0 (node (node X1 (node (node X2 X0) (node X1 X1))) X0)) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) * (node (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) (node (node X3 (node X1 (node X3 X3))) (node X0 (node (node X1 (node X2 (node X1 X1))) X0))))  ->  X3 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (l (l (r a))) (node (l (r (l (r a)))) (node (l (l (r a))) (l (l (r a)))))) (l a))) ∧ b = (node (node (l a) (node (node (l (l (r a))) (node (l (r (l (r a)))) (node (l (l (r a))) (l (l (r a)))))) (l a))) (node (node (l (l (r b))) (node (l (l (r a))) (node (l (l (r b))) (l (l (r b)))))) (node (l a) (node (node (l (l (r a))) (node (l (r (l (r a)))) (node (l (l (r a))) (l (l (r a)))))) (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) ∧ b = (node (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) (node (node X3 (node X1 (node X3 X3))) (node X0 (node (node X1 (node X2 (node X1 X1))) X0)))) :=
  ⟨(l a), (l (l (r a))), (l (r (l (r a)))), (l (l (r b))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) (node (node X0 (node (node X1 (node X2 (node X1 X1))) X0)) (node (node X3 (node X1 (node X3 X3))) (node X0 (node (node X1 (node X2 (node X1 X1))) X0)))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) * (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1)  ->  X0 -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a))))) (node (node (l (r (l a))) (node (node (l (l (r (l (r a))))) (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a)))))) (node (l (r (l a))) (l (r (l a)))))) (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a))))))) ∧ b = (node (node (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a))))) (node (node (l (r (l a))) (node (node (l (l (r (l (r a))))) (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a)))))) (node (l (r (l a))) (l (r (l a)))))) (node (l (l a)) (node (l (r (l a))) (node (l (l a)) (l (l a))))))) (l (r (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) ∧ b = (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r (l (r a))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) * (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) (node (node X3 (node X0 (node X3 X3))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1)))  ->  X3 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (r (l (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (r (l (l a))))) ∧ b = (node (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (r (l (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (r (l (l a))))) (node (node (l (l (r b))) (node (l (l (l a))) (node (l (l (r b))) (l (l (r b)))))) (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (r (l (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (r (l (l a)))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) ∧ b = (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) (node (node X3 (node X0 (node X3 X3))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (l (l (r (l (r (l a)))))), (l (l (r b))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1) (node (node X3 (node X0 (node X3 X3))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X1 (node (node X2 (node X0 (node X1 (node X0 X0)))) (node X1 X1))) (node X0 (node X1 (node X0 X0))))) X1))) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) * (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) (node (node X4 (node X0 (node X4 X4))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2)))  ->  X4 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (l (r (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (l (r (l a)))) (l (l (r (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (l (r (l a))))) ∧ b = (node (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (l (r (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (l (r (l a)))) (l (l (r (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (l (r (l a))))) (node (node (l (l (r b))) (node (l (l (l a))) (node (l (l (r b))) (l (l (r b)))))) (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))) (node (node (l (l (r (l a)))) (node (node (l (l (r (l (r (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a))))))) (node (l (l (r (l a)))) (l (l (r (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (l (l (r (l a)))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) ∧ b = (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) (node (node X4 (node X0 (node X4 X4))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (l (l (r (l a)))), (l (l (r (l (r (l a)))))), (l (l (r b))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 : Tr) : c5 (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) (node (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2) (node (node X4 (node X0 (node X4 X4))) (node (node (node X0 (node X1 (node X0 X0))) (node (node X2 (node (node X3 (node X0 (node X1 (node X0 X0)))) (node X2 X2))) (node X0 (node X1 (node X0 X0))))) X2))) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r b))) else if c2 a b then (l (l (r b))) else if c3 a b then (l (l a)) else if c4 a b then (l (l (r b))) else if c5 a b then (l (l (r b))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r b))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (r b))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l a)) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (l (r b))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l (l (r b))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op v1 (op v1 (op (op v0 (op (op v2 v1) (op v0 v0))) v1))) := by
  by_cases hm1 : c1 v2 v1
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) = v1 := by grind
    subst e1_0
    have e1_1 : v2 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (op v0 (op p1001 (op v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
    have hn2 : ¬ c1 v0 v0 := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 v0 v0 := by
      intro h
      obtain ⟨p1009, p1010, p1011, p1012, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 v0 v0 := by
      intro h
      obtain ⟨p1013, p1014, p1015, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c4 v0 v0 := by
      intro h
      obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c5 v0 v0 := by
      intro h
      obtain ⟨p1020, p1021, p1022, p1023, p1024, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4 hn5 hn6]
    show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (op v0 (op p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
    have hn7 : ¬ c1 p1001 (node v0 v0) := by
      intro h
      obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c2 p1001 (node v0 v0) := by
      intro h
      obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c3 p1001 (node v0 v0) := by
      intro h
      obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c4 p1001 (node v0 v0) := by
      intro h
      obtain ⟨p1035, p1036, p1037, p1038, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c5 p1001 (node v0 v0) := by
      intro h
      obtain ⟨p1039, p1040, p1041, p1042, p1043, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn7 hn8 hn9 hn10 hn11]
    show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (op v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
    have hn12 : ¬ c1 v0 (node p1001 (node v0 v0)) := by
      intro h
      obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c2 v0 (node p1001 (node v0 v0)) := by
      intro h
      obtain ⟨p1047, p1048, p1049, p1050, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn14 : ¬ c3 v0 (node p1001 (node v0 v0)) := by
      intro h
      obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c4 v0 (node p1001 (node v0 v0)) := by
      intro h
      obtain ⟨p1054, p1055, p1056, p1057, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c5 v0 (node p1001 (node v0 v0)) := by
      intro h
      obtain ⟨p1058, p1059, p1060, p1061, p1062, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn12 hn13 hn14 hn15 hn16]
    show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
    by_cases hm17 : c1 (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))
    · obtain ⟨p1063, p1064, p1065, ea17, eb17⟩ := c1_elim hm17
      have e17_0 : (node v0 (node p1001 (node v0 v0))) = v2 := by grind
      subst e17_0
      have e17_1 : (node v0 (node p1001 (node v0 v0))) = p1063 := by grind
      subst e17_1
      have e17_2 : p1001 = p1064 := by grind
      subst e17_2
      have e17_3 : p1002 = p1065 := by grind
      subst e17_3
      rw [op_c1 hm17]
      show v0 = (op (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) (op (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001))
      have hn18 : ¬ c1 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001 := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001 := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001 := by
        intro h
        obtain ⟨p1076, p1077, p1078, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c4 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001 := by
        intro h
        obtain ⟨p1079, p1080, p1081, p1082, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c5 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001 := by
        intro h
        obtain ⟨p1083, p1084, p1085, p1086, p1087, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show v0 = (op (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) (node (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001))
      have hn23 : ¬ c1 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) (node (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001) := by
        intro h
        obtain ⟨p1088, p1089, p1090, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) (node (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001) := by
        intro h
        obtain ⟨p1091, p1092, p1093, p1094, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy25 : c3 (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) (node (node (node v0 (node p1001 (node v0 v0))) (node (node p1001 (node (node p1002 (node v0 (node p1001 (node v0 v0)))) (node p1001 p1001))) (node v0 (node p1001 (node v0 v0))))) p1001) := c3_intro v0 p1001 p1002
      rw [op_c3 hn23 hn24 hy25]
      show v0 = v0
      rfl
    · have hn26 : ¬ c2 (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) := by
        intro h
        obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c3 (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) := by
        intro h
        obtain ⟨p1102, p1103, p1104, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c4 (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) := by
        intro h
        obtain ⟨p1105, p1106, p1107, p1108, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn29 : ¬ c5 (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) := by
        intro h
        obtain ⟨p1109, p1110, p1111, p1112, p1113, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm17 hn26 hn27 hn28 hn29]
      show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
      have hn30 : ¬ c1 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))) := by
        intro h
        obtain ⟨p1114, p1115, p1116, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c2 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))) := by
        intro h
        obtain ⟨p1117, p1118, p1119, p1120, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn32 : ¬ c3 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))) := by
        intro h
        obtain ⟨p1121, p1122, p1123, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c4 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))) := by
        intro h
        obtain ⟨p1124, p1125, p1126, p1127, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c5 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2))) := by
        intro h
        obtain ⟨p1128, p1129, p1130, p1131, p1132, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn30 hn31 hn32 hn33 hn34]
      show v0 = (op (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))))
      have hn35 : ¬ c1 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))) := by
        intro h
        obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy36 : c2 (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)) (node (node v0 (node p1001 (node v0 v0))) (node v2 (node (node p1001 (node (node p1002 v2) (node p1001 p1001))) v2)))) := c2_intro v2 p1001 (node p1002 v2) v0
      rw [op_c2 hn35 hy36]
      show v0 = v0
      rfl
  · by_cases hm37 : c2 v2 v1
    · obtain ⟨p1140, p1141, p1142, p1143, ea37, eb37⟩ := c2_elim hm37
      have e37_0 : (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) = v1 := by grind
      subst e37_0
      have e37_1 : (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) = v2 := by grind
      subst e37_1
      rw [op_c2 hm1 hm37]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (op v0 (op p1143 (op v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn38 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1151, p1152, p1153, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1154, p1155, p1156, p1157, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c3 v0 v0 := by
        intro h
        obtain ⟨p1158, p1159, p1160, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c4 v0 v0 := by
        intro h
        obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c5 v0 v0 := by
        intro h
        obtain ⟨p1165, p1166, p1167, p1168, p1169, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn38 hn39 hn40 hn41 hn42]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (op v0 (op p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn43 : ¬ c1 p1143 (node v0 v0) := by
        intro h
        obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c2 p1143 (node v0 v0) := by
        intro h
        obtain ⟨p1173, p1174, p1175, p1176, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c3 p1143 (node v0 v0) := by
        intro h
        obtain ⟨p1177, p1178, p1179, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c4 p1143 (node v0 v0) := by
        intro h
        obtain ⟨p1180, p1181, p1182, p1183, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c5 p1143 (node v0 v0) := by
        intro h
        obtain ⟨p1184, p1185, p1186, p1187, p1188, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn43 hn44 hn45 hn46 hn47]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (op v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn48 : ¬ c1 v0 (node p1143 (node v0 v0)) := by
        intro h
        obtain ⟨p1189, p1190, p1191, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c2 v0 (node p1143 (node v0 v0)) := by
        intro h
        obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c3 v0 (node p1143 (node v0 v0)) := by
        intro h
        obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c4 v0 (node p1143 (node v0 v0)) := by
        intro h
        obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c5 v0 (node p1143 (node v0 v0)) := by
        intro h
        obtain ⟨p1203, p1204, p1205, p1206, p1207, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn48 hn49 hn50 hn51 hn52]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn53 : ¬ c1 (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) := by
        intro h
        obtain ⟨p1208, p1209, p1210, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c2 (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) := by
        intro h
        obtain ⟨p1211, p1212, p1213, p1214, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c3 (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) := by
        intro h
        obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn56 : ¬ c4 (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) := by
        intro h
        obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c5 (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) := by
        intro h
        obtain ⟨p1222, p1223, p1224, p1225, p1226, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn53 hn54 hn55 hn56 hn57]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn58 : ¬ c1 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140))))) := by
        intro h
        obtain ⟨p1227, p1228, p1229, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c2 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140))))) := by
        intro h
        obtain ⟨p1230, p1231, p1232, p1233, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c3 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140))))) := by
        intro h
        obtain ⟨p1234, p1235, p1236, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c4 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140))))) := by
        intro h
        obtain ⟨p1237, p1238, p1239, p1240, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c5 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140))))) := by
        intro h
        obtain ⟨p1241, p1242, p1243, p1244, p1245, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn58 hn59 hn60 hn61 hn62]
      show v0 = (op (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))))
      have hn63 : ¬ c1 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))) := by
        intro h
        obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy64 : c2 (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))) (node (node v0 (node p1143 (node v0 v0))) (node (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) (node (node p1143 (node p1141 (node p1143 p1143))) (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)))))) := c2_intro (node p1140 (node (node p1141 (node p1142 (node p1141 p1141))) p1140)) p1143 p1141 v0
      rw [op_c2 hn63 hy64]
      show v0 = v0
      rfl
    · by_cases hm65 : c3 v2 v1
      · obtain ⟨p1253, p1254, p1255, ea65, eb65⟩ := c3_elim hm65
        have e65_0 : (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) = v1 := by grind
        subst e65_0
        have e65_1 : (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) = v2 := by grind
        subst e65_1
        rw [op_c3 hm1 hm37 hm65]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (op v0 (op p1253 (op v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn66 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1266, p1267, p1268, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1269, p1270, p1271, p1272, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1273, p1274, p1275, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c4 v0 v0 := by
          intro h
          obtain ⟨p1276, p1277, p1278, p1279, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c5 v0 v0 := by
          intro h
          obtain ⟨p1280, p1281, p1282, p1283, p1284, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn66 hn67 hn68 hn69 hn70]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (op v0 (op p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn71 : ¬ c1 p1253 (node v0 v0) := by
          intro h
          obtain ⟨p1285, p1286, p1287, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c2 p1253 (node v0 v0) := by
          intro h
          obtain ⟨p1288, p1289, p1290, p1291, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c3 p1253 (node v0 v0) := by
          intro h
          obtain ⟨p1292, p1293, p1294, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c4 p1253 (node v0 v0) := by
          intro h
          obtain ⟨p1295, p1296, p1297, p1298, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c5 p1253 (node v0 v0) := by
          intro h
          obtain ⟨p1299, p1300, p1301, p1302, p1303, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn71 hn72 hn73 hn74 hn75]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (op v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn76 : ¬ c1 v0 (node p1253 (node v0 v0)) := by
          intro h
          obtain ⟨p1304, p1305, p1306, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 v0 (node p1253 (node v0 v0)) := by
          intro h
          obtain ⟨p1307, p1308, p1309, p1310, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 v0 (node p1253 (node v0 v0)) := by
          intro h
          obtain ⟨p1311, p1312, p1313, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c4 v0 (node p1253 (node v0 v0)) := by
          intro h
          obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c5 v0 (node p1253 (node v0 v0)) := by
          intro h
          obtain ⟨p1318, p1319, p1320, p1321, p1322, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn76 hn77 hn78 hn79 hn80]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn81 : ¬ c1 (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) := by
          intro h
          obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c2 (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) := by
          intro h
          obtain ⟨p1326, p1327, p1328, p1329, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c3 (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) := by
          intro h
          obtain ⟨p1330, p1331, p1332, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c4 (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) := by
          intro h
          obtain ⟨p1333, p1334, p1335, p1336, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c5 (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) := by
          intro h
          obtain ⟨p1337, p1338, p1339, p1340, p1341, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn81 hn82 hn83 hn84 hn85]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn86 : ¬ c1 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254)) := by
          intro h
          obtain ⟨p1342, p1343, p1344, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c2 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254)) := by
          intro h
          obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c3 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254)) := by
          intro h
          obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c4 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254)) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c5 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254)) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, p1360, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn86 hn87 hn88 hn89 hn90]
        show v0 = (op (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))))
        have hn91 : ¬ c1 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))) := by
          intro h
          obtain ⟨p1361, p1362, p1363, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c2 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))) := by
          intro h
          obtain ⟨p1364, p1365, p1366, p1367, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c3 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))) := by
          intro h
          obtain ⟨p1368, p1369, p1370, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy94 : c4 (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254) (node (node v0 (node p1253 (node v0 v0))) (node (node (node p1253 (node p1254 (node p1253 p1253))) (node (node p1254 (node (node p1255 (node p1253 (node p1254 (node p1253 p1253)))) (node p1254 p1254))) (node p1253 (node p1254 (node p1253 p1253))))) p1254))) := c4_intro p1253 p1254 p1255 v0
        rw [op_c4 hn91 hn92 hn93 hy94]
        show v0 = v0
        rfl
      · by_cases hm95 : c4 v2 v1
        · obtain ⟨p1375, p1376, p1377, p1378, ea95, eb95⟩ := c4_elim hm95
          have e95_0 : (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) = v1 := by grind
          subst e95_0
          have e95_1 : (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) = v2 := by grind
          subst e95_1
          rw [op_c4 hm1 hm37 hm65 hm95]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (op v0 (op p1378 (op v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn96 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1393, p1394, p1395, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1396, p1397, p1398, p1399, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1400, p1401, p1402, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn99 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1403, p1404, p1405, p1406, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p1407, p1408, p1409, p1410, p1411, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn96 hn97 hn98 hn99 hn100]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (op v0 (op p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn101 : ¬ c1 p1378 (node v0 v0) := by
            intro h
            obtain ⟨p1412, p1413, p1414, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c2 p1378 (node v0 v0) := by
            intro h
            obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn103 : ¬ c3 p1378 (node v0 v0) := by
            intro h
            obtain ⟨p1419, p1420, p1421, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c4 p1378 (node v0 v0) := by
            intro h
            obtain ⟨p1422, p1423, p1424, p1425, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn105 : ¬ c5 p1378 (node v0 v0) := by
            intro h
            obtain ⟨p1426, p1427, p1428, p1429, p1430, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn101 hn102 hn103 hn104 hn105]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (op v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn106 : ¬ c1 v0 (node p1378 (node v0 v0)) := by
            intro h
            obtain ⟨p1431, p1432, p1433, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c2 v0 (node p1378 (node v0 v0)) := by
            intro h
            obtain ⟨p1434, p1435, p1436, p1437, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c3 v0 (node p1378 (node v0 v0)) := by
            intro h
            obtain ⟨p1438, p1439, p1440, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c4 v0 (node p1378 (node v0 v0)) := by
            intro h
            obtain ⟨p1441, p1442, p1443, p1444, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c5 v0 (node p1378 (node v0 v0)) := by
            intro h
            obtain ⟨p1445, p1446, p1447, p1448, p1449, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn106 hn107 hn108 hn109 hn110]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn111 : ¬ c1 (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) := by
            intro h
            obtain ⟨p1450, p1451, p1452, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) := by
            intro h
            obtain ⟨p1453, p1454, p1455, p1456, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) := by
            intro h
            obtain ⟨p1457, p1458, p1459, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) := by
            intro h
            obtain ⟨p1460, p1461, p1462, p1463, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c5 (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) := by
            intro h
            obtain ⟨p1464, p1465, p1466, p1467, p1468, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114 hn115]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn116 : ¬ c1 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376)))) := by
            intro h
            obtain ⟨p1469, p1470, p1471, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c2 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376)))) := by
            intro h
            obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c3 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376)))) := by
            intro h
            obtain ⟨p1476, p1477, p1478, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn119 : ¬ c4 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376)))) := by
            intro h
            obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c5 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376)))) := by
            intro h
            obtain ⟨p1483, p1484, p1485, p1486, p1487, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn116 hn117 hn118 hn119 hn120]
          show v0 = (op (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))))
          have hn121 : ¬ c1 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))) := by
            intro h
            obtain ⟨p1488, p1489, p1490, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy122 : c2 (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))) (node (node v0 (node p1378 (node v0 v0))) (node (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) (node (node p1378 (node p1375 (node p1378 p1378))) (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376))))) := c2_intro (node (node (node p1375 (node p1376 (node p1375 p1375))) (node (node p1376 (node (node p1377 (node p1375 (node p1376 (node p1375 p1375)))) (node p1376 p1376))) (node p1375 (node p1376 (node p1375 p1375))))) p1376) p1378 p1375 v0
          rw [op_c2 hn121 hy122]
          show v0 = v0
          rfl
        · by_cases hm123 : c5 v2 v1
          · obtain ⟨p1495, p1496, p1497, p1498, p1499, ea123, eb123⟩ := c5_elim hm123
            have e123_0 : (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) = v1 := by grind
            subst e123_0
            have e123_1 : (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) = v2 := by grind
            subst e123_1
            rw [op_c5 hm1 hm37 hm65 hm95 hm123]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (op v0 (op p1499 (op v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn124 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p1519, p1520, p1521, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p1522, p1523, p1524, p1525, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p1526, p1527, p1528, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn127 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p1529, p1530, p1531, p1532, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn128 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p1533, p1534, p1535, p1536, p1537, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn124 hn125 hn126 hn127 hn128]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (op v0 (op p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn129 : ¬ c1 p1499 (node v0 v0) := by
              intro h
              obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c2 p1499 (node v0 v0) := by
              intro h
              obtain ⟨p1541, p1542, p1543, p1544, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn131 : ¬ c3 p1499 (node v0 v0) := by
              intro h
              obtain ⟨p1545, p1546, p1547, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn132 : ¬ c4 p1499 (node v0 v0) := by
              intro h
              obtain ⟨p1548, p1549, p1550, p1551, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn133 : ¬ c5 p1499 (node v0 v0) := by
              intro h
              obtain ⟨p1552, p1553, p1554, p1555, p1556, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn129 hn130 hn131 hn132 hn133]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (op v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn134 : ¬ c1 v0 (node p1499 (node v0 v0)) := by
              intro h
              obtain ⟨p1557, p1558, p1559, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c2 v0 (node p1499 (node v0 v0)) := by
              intro h
              obtain ⟨p1560, p1561, p1562, p1563, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c3 v0 (node p1499 (node v0 v0)) := by
              intro h
              obtain ⟨p1564, p1565, p1566, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c4 v0 (node p1499 (node v0 v0)) := by
              intro h
              obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c5 v0 (node p1499 (node v0 v0)) := by
              intro h
              obtain ⟨p1571, p1572, p1573, p1574, p1575, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn134 hn135 hn136 hn137 hn138]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn139 : ¬ c1 (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) := by
              intro h
              obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c2 (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) := by
              intro h
              obtain ⟨p1579, p1580, p1581, p1582, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c3 (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) := by
              intro h
              obtain ⟨p1583, p1584, p1585, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c4 (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) := by
              intro h
              obtain ⟨p1586, p1587, p1588, p1589, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c5 (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) := by
              intro h
              obtain ⟨p1590, p1591, p1592, p1593, p1594, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn139 hn140 hn141 hn142 hn143]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn144 : ¬ c1 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497)))) := by
              intro h
              obtain ⟨p1595, p1596, p1597, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c2 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497)))) := by
              intro h
              obtain ⟨p1598, p1599, p1600, p1601, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c3 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497)))) := by
              intro h
              obtain ⟨p1602, p1603, p1604, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c4 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497)))) := by
              intro h
              obtain ⟨p1605, p1606, p1607, p1608, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn148 : ¬ c5 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497)))) := by
              intro h
              obtain ⟨p1609, p1610, p1611, p1612, p1613, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn144 hn145 hn146 hn147 hn148]
            show v0 = (op (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))))
            have hn149 : ¬ c1 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))) := by
              intro h
              obtain ⟨p1614, p1615, p1616, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy150 : c2 (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))) (node (node v0 (node p1499 (node v0 v0))) (node (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) (node (node p1499 (node p1495 (node p1499 p1499))) (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497))))) := c2_intro (node (node (node p1495 (node p1496 (node p1495 p1495))) (node (node p1497 (node (node p1498 (node p1495 (node p1496 (node p1495 p1495)))) (node p1497 p1497))) (node p1495 (node p1496 (node p1495 p1495))))) p1497) p1499 p1495 v0
            rw [op_c2 hn149 hy150]
            show v0 = v0
            rfl
          · rw [op_free hm1 hm37 hm65 hm95 hm123]
            show v0 = (op v1 (op v1 (op (op v0 (op (node v2 v1) (op v0 v0))) v1)))
            have hn151 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p1621, p1622, p1623, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p1624, p1625, p1626, p1627, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p1628, p1629, p1630, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p1635, p1636, p1637, p1638, p1639, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn151 hn152 hn153 hn154 hn155]
            show v0 = (op v1 (op v1 (op (op v0 (op (node v2 v1) (node v0 v0))) v1)))
            have hn156 : ¬ c1 (node v2 v1) (node v0 v0) := by
              intro h
              obtain ⟨p1640, p1641, p1642, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c2 (node v2 v1) (node v0 v0) := by
              intro h
              obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c3 (node v2 v1) (node v0 v0) := by
              intro h
              obtain ⟨p1647, p1648, p1649, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c4 (node v2 v1) (node v0 v0) := by
              intro h
              obtain ⟨p1650, p1651, p1652, p1653, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c5 (node v2 v1) (node v0 v0) := by
              intro h
              obtain ⟨p1654, p1655, p1656, p1657, p1658, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn156 hn157 hn158 hn159 hn160]
            show v0 = (op v1 (op v1 (op (op v0 (node (node v2 v1) (node v0 v0))) v1)))
            have hn161 : ¬ c1 v0 (node (node v2 v1) (node v0 v0)) := by
              intro h
              obtain ⟨p1659, p1660, p1661, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c2 v0 (node (node v2 v1) (node v0 v0)) := by
              intro h
              obtain ⟨p1662, p1663, p1664, p1665, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c3 v0 (node (node v2 v1) (node v0 v0)) := by
              intro h
              obtain ⟨p1666, p1667, p1668, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c4 v0 (node (node v2 v1) (node v0 v0)) := by
              intro h
              obtain ⟨p1669, p1670, p1671, p1672, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c5 v0 (node (node v2 v1) (node v0 v0)) := by
              intro h
              obtain ⟨p1673, p1674, p1675, p1676, p1677, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn161 hn162 hn163 hn164 hn165]
            show v0 = (op v1 (op v1 (op (node v0 (node (node v2 v1) (node v0 v0))) v1)))
            have hn166 : ¬ c1 (node v0 (node (node v2 v1) (node v0 v0))) v1 := by
              intro h
              obtain ⟨p1678, p1679, p1680, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c2 (node v0 (node (node v2 v1) (node v0 v0))) v1 := by
              intro h
              obtain ⟨p1681, p1682, p1683, p1684, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c3 (node v0 (node (node v2 v1) (node v0 v0))) v1 := by
              intro h
              obtain ⟨p1685, p1686, p1687, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c4 (node v0 (node (node v2 v1) (node v0 v0))) v1 := by
              intro h
              obtain ⟨p1688, p1689, p1690, p1691, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c5 (node v0 (node (node v2 v1) (node v0 v0))) v1 := by
              intro h
              obtain ⟨p1692, p1693, p1694, p1695, p1696, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn166 hn167 hn168 hn169 hn170]
            show v0 = (op v1 (op v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1)))
            have hn171 : ¬ c1 v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1) := by
              intro h
              obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn172 : ¬ c2 v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1) := by
              intro h
              obtain ⟨p1700, p1701, p1702, p1703, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c3 v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1) := by
              intro h
              obtain ⟨p1704, p1705, p1706, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c4 v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1) := by
              intro h
              obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c5 v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1) := by
              intro h
              obtain ⟨p1711, p1712, p1713, p1714, p1715, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn171 hn172 hn173 hn174 hn175]
            show v0 = (op v1 (node v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1)))
            have hy176 : c1 v1 (node v1 (node (node v0 (node (node v2 v1) (node v0 v0))) v1)) := c1_intro v1 v0 v2
            rw [op_c1 hy176]
            show v0 = v0
            rfl

end MDLab.TermModel.Ac4f3498830

#print axioms MDLab.TermModel.Ac4f3498830.law
