/-!
# A term model for  x = y*(y*(((z*(y*w))*(x*x))*y))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Afac0fa6ba6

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

/-- rule 1:  (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) * (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)  ->  (node X0 (node X1 X1)) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) ∧ b = (node (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1, a = (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) ∧ b = (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 : Tr) : c1 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) * (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) ∧ b = (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) (l (r (l (r a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) ∧ b = (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r a))), (l (r (l (r a)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) * (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2)  ->  X3 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) ∧ b = (node (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) ∧ b = (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) :=
  ⟨(l (l (l (l a)))), (l (r (l (l (l a))))), (l (r (l (l a)))), (l (r (l a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node X0 (node (node X1 (node X2 X2)) X0))  ->  X2 -/
def c4 (a b : Tr) : Prop := b = (node a (node (node (l (l (r b))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X0 (node (node X1 (node X2 X2)) X0)) :=
  ⟨a, (l (l (r b))), (l (r (l (r b)))), rfl, h⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 X0 (node X0 (node (node X1 (node X2 X2)) X0)) := by
  simp [c4, l, r]

/-- rule 5:  X0 * (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0))  ->  X3 -/
def c5 (a b : Tr) : Prop := b = (node a (node (node (node (l (l (l (r b)))) (node a (r (r (l (l (r b))))))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0)) :=
  ⟨a, (l (l (l (r b)))), (r (r (l (l (r b))))), (l (r (l (r b)))), rfl, h⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 X0 (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0)) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) else if c2 a b then (l (r (l a))) else if c3 a b then (l (r (l a))) else if c4 a b then (l (r (l (r b)))) else if c5 a b then (l (r (l (r b)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (r (l (r b)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l (r (l (r b)))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op v1 (op (op (op v2 (op v1 v3)) (op v0 v0)) v1))) := by
  by_cases hm1 : c1 v1 v3
  · obtain ⟨p1000, p1001, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) = v1 := by grind
    subst e1_0
    have e1_1 : (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) p1001) = v3 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (op (op v2 (node p1000 (node p1001 p1001))) (op v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
    by_cases hm2 : c1 v2 (node p1000 (node p1001 p1001))
    · obtain ⟨p1004, p1005, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) = v2 := by grind
      subst e2_0
      have e2_1 : (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) = p1000 := by grind
      subst e2_1
      have e2_2 : (node p1001 p1001) = p1005 := by grind
      subst e2_2
      rw [op_c1 hm2]
      show v0 = (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (op (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (op v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))))
      have hn3 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1008, p1009, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn4 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 v0 v0 := by
        intro h
        obtain ⟨p1014, p1015, p1016, p1017, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn6 : ¬ c4 v0 v0 := by
        intro h
        obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn7 : ¬ c5 v0 v0 := by
        intro h
        obtain ⟨p1021, p1022, p1023, p1024, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5 hn6 hn7]
      show v0 = (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (op (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))))
      have hn8 : ¬ c1 (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0) := by
        intro h
        obtain ⟨p1025, p1026, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c2 (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0) := by
        intro h
        obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c3 (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0) := by
        intro h
        obtain ⟨p1031, p1032, p1033, p1034, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c4 (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0) := by
        intro h
        obtain ⟨p1035, p1036, p1037, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c5 (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0) := by
        intro h
        obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn8 hn9 hn10 hn11 hn12]
      show v0 = (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))))
      have hn13 : ¬ c1 (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) := by
        intro h
        obtain ⟨p1042, p1043, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) := by
        intro h
        obtain ⟨p1044, p1045, p1046, p1047, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show v0 = (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))))
      have hn18 : ¬ c1 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001)) := by
        intro h
        obtain ⟨p1059, p1060, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001)) := by
        intro h
        obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001)) := by
        intro h
        obtain ⟨p1065, p1066, p1067, p1068, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c4 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001)) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c5 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001)) := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show v0 = (op (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))))
      have hn23 : ¬ c1 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))) := by
        intro h
        obtain ⟨p1076, p1077, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))) := by
        intro h
        obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c3 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))) := by
        intro h
        obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy26 : c4 (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node v0 v0)) (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001))) := c4_intro (node (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)) (node (node (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node (node p1004 (node (node p1001 p1001) (node p1001 p1001))) (node p1004 (node (node p1001 p1001) (node p1001 p1001))))) (node p1001 p1001)) (node p1001 p1001)))) p1001) (node p1004 (node (node p1001 p1001) (node p1001 p1001))) v0
      rw [op_c4 hn23 hn24 hn25 hy26]
      show v0 = v0
      rfl
    · by_cases hm27 : c2 v2 (node p1000 (node p1001 p1001))
      · obtain ⟨p1089, p1090, p1091, p1092, ea27, eb27⟩ := c2_elim hm27
        have e27_0 : (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) = v2 := by grind
        subst e27_0
        have e27_1 : (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) = p1000 := by grind
        subst e27_1
        have e27_2 : (node p1001 p1001) = p1092 := by grind
        subst e27_2
        rw [op_c2 hm2 hm27]
        show v0 = (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (op p1090 (op v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))))
        have hn28 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1099, p1100, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1105, p1106, p1107, p1108, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c4 v0 v0 := by
          intro h
          obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn32 : ¬ c5 v0 v0 := by
          intro h
          obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn28 hn29 hn30 hn31 hn32]
        show v0 = (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (op p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))))
        have hn33 : ¬ c1 p1090 (node v0 v0) := by
          intro h
          obtain ⟨p1116, p1117, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c2 p1090 (node v0 v0) := by
          intro h
          obtain ⟨p1118, p1119, p1120, p1121, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c3 p1090 (node v0 v0) := by
          intro h
          obtain ⟨p1122, p1123, p1124, p1125, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c4 p1090 (node v0 v0) := by
          intro h
          obtain ⟨p1126, p1127, p1128, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c5 p1090 (node v0 v0) := by
          intro h
          obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn33 hn34 hn35 hn36 hn37]
        show v0 = (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))))
        have hn38 : ¬ c1 (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) := by
          intro h
          obtain ⟨p1133, p1134, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c2 (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) := by
          intro h
          obtain ⟨p1135, p1136, p1137, p1138, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c3 (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) := by
          intro h
          obtain ⟨p1139, p1140, p1141, p1142, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c4 (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn42 : ¬ c5 (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) := by
          intro h
          obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn38 hn39 hn40 hn41 hn42]
        show v0 = (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))))
        have hn43 : ¬ c1 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001)) := by
          intro h
          obtain ⟨p1150, p1151, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn44 : ¬ c2 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001)) := by
          intro h
          obtain ⟨p1152, p1153, p1154, p1155, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c3 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001)) := by
          intro h
          obtain ⟨p1156, p1157, p1158, p1159, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c4 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001)) := by
          intro h
          obtain ⟨p1160, p1161, p1162, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn47 : ¬ c5 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001)) := by
          intro h
          obtain ⟨p1163, p1164, p1165, p1166, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn43 hn44 hn45 hn46 hn47]
        show v0 = (op (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))))
        have hn48 : ¬ c1 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))) := by
          intro h
          obtain ⟨p1167, p1168, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c2 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))) := by
          intro h
          obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c3 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))) := by
          intro h
          obtain ⟨p1173, p1174, p1175, p1176, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy51 : c4 (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) (node (node p1090 (node v0 v0)) (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001))) := c4_intro (node (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)) (node (node (node p1089 (node p1090 p1090)) (node (node p1091 (node (node p1001 p1001) (node p1001 p1001))) (node p1089 (node p1090 p1090)))) (node p1001 p1001)))) p1001) p1090 v0
        rw [op_c4 hn48 hn49 hn50 hy51]
        show v0 = v0
        rfl
      · by_cases hm52 : c3 v2 (node p1000 (node p1001 p1001))
        · obtain ⟨p1180, p1181, p1182, p1183, ea52, eb52⟩ := c3_elim hm52
          have e52_0 : (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) = v2 := by grind
          subst e52_0
          have e52_1 : (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) = p1000 := by grind
          subst e52_1
          have e52_2 : (node p1001 p1001) = p1182 := by grind
          subst e52_2
          rw [op_c3 hm2 hm27 hm52]
          show v0 = (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (op p1183 (op v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))))
          have hn53 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1194, p1195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1196, p1197, p1198, p1199, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1200, p1201, p1202, p1203, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn56 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1204, p1205, p1206, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn57 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p1207, p1208, p1209, p1210, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn53 hn54 hn55 hn56 hn57]
          show v0 = (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (op p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))))
          have hn58 : ¬ c1 p1183 (node v0 v0) := by
            intro h
            obtain ⟨p1211, p1212, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c2 p1183 (node v0 v0) := by
            intro h
            obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn60 : ¬ c3 p1183 (node v0 v0) := by
            intro h
            obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn61 : ¬ c4 p1183 (node v0 v0) := by
            intro h
            obtain ⟨p1221, p1222, p1223, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c5 p1183 (node v0 v0) := by
            intro h
            obtain ⟨p1224, p1225, p1226, p1227, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn58 hn59 hn60 hn61 hn62]
          show v0 = (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))))
          have hn63 : ¬ c1 (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) := by
            intro h
            obtain ⟨p1228, p1229, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c2 (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) := by
            intro h
            obtain ⟨p1230, p1231, p1232, p1233, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn65 : ¬ c3 (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) := by
            intro h
            obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c4 (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) := by
            intro h
            obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c5 (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) := by
            intro h
            obtain ⟨p1241, p1242, p1243, p1244, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn63 hn64 hn65 hn66 hn67]
          show v0 = (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))))
          have hn68 : ¬ c1 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001)) := by
            intro h
            obtain ⟨p1245, p1246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c2 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001)) := by
            intro h
            obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c3 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001)) := by
            intro h
            obtain ⟨p1251, p1252, p1253, p1254, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c4 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001)) := by
            intro h
            obtain ⟨p1255, p1256, p1257, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c5 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001)) := by
            intro h
            obtain ⟨p1258, p1259, p1260, p1261, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn68 hn69 hn70 hn71 hn72]
          show v0 = (op (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))))
          have hn73 : ¬ c1 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))) := by
            intro h
            obtain ⟨p1262, p1263, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c2 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))) := by
            intro h
            obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c3 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))) := by
            intro h
            obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy76 : c4 (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) (node (node p1183 (node v0 v0)) (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001))) := c4_intro (node (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)) (node (node (node (node (node p1180 (node p1181 p1181)) (node (node p1001 p1001) (node p1001 p1001))) (node p1183 p1183)) p1181) (node p1001 p1001)))) p1001) p1183 v0
          rw [op_c4 hn73 hn74 hn75 hy76]
          show v0 = v0
          rfl
        · by_cases hm77 : c4 v2 (node p1000 (node p1001 p1001))
          · obtain ⟨p1275, p1276, p1277, ea77, eb77⟩ := c4_elim hm77
            have e77_0 : (node p1276 (node p1277 p1277)) = v2 := by grind
            subst e77_0
            have e77_1 : (node p1276 (node p1277 p1277)) = p1000 := by grind
            subst e77_1
            have e77_2 : (node p1276 (node p1277 p1277)) = p1001 := by grind
            subst e77_2
            have e77_3 : (node p1276 (node p1277 p1277)) = p1275 := by grind
            subst e77_3
            rw [op_c4 hm2 hm27 hm52 hm77]
            show v0 = (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (op p1277 (op v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))))
            have hn78 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p1291, p1292, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p1304, p1305, p1306, p1307, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn78 hn79 hn80 hn81 hn82]
            show v0 = (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (op p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))))
            have hn83 : ¬ c1 p1277 (node v0 v0) := by
              intro h
              obtain ⟨p1308, p1309, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c2 p1277 (node v0 v0) := by
              intro h
              obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c3 p1277 (node v0 v0) := by
              intro h
              obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn86 : ¬ c4 p1277 (node v0 v0) := by
              intro h
              obtain ⟨p1318, p1319, p1320, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c5 p1277 (node v0 v0) := by
              intro h
              obtain ⟨p1321, p1322, p1323, p1324, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn83 hn84 hn85 hn86 hn87]
            show v0 = (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))))
            have hn88 : ¬ c1 (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) := by
              intro h
              obtain ⟨p1325, p1326, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn89 : ¬ c2 (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) := by
              intro h
              obtain ⟨p1327, p1328, p1329, p1330, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn90 : ¬ c3 (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) := by
              intro h
              obtain ⟨p1331, p1332, p1333, p1334, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c4 (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) := by
              intro h
              obtain ⟨p1335, p1336, p1337, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c5 (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn88 hn89 hn90 hn91 hn92]
            show v0 = (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))))
            have hn93 : ¬ c1 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277)))) := by
              intro h
              obtain ⟨p1342, p1343, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c2 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277)))) := by
              intro h
              obtain ⟨p1344, p1345, p1346, p1347, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c3 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277)))) := by
              intro h
              obtain ⟨p1348, p1349, p1350, p1351, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c4 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277)))) := by
              intro h
              obtain ⟨p1352, p1353, p1354, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c5 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277)))) := by
              intro h
              obtain ⟨p1355, p1356, p1357, p1358, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn93 hn94 hn95 hn96 hn97]
            show v0 = (op (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))))
            have hn98 : ¬ c1 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))) := by
              intro h
              obtain ⟨p1359, p1360, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c2 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))) := by
              intro h
              obtain ⟨p1361, p1362, p1363, p1364, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn100 : ¬ c3 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))) := by
              intro h
              obtain ⟨p1365, p1366, p1367, p1368, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy101 : c4 (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) (node (node p1277 (node v0 v0)) (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))))) := c4_intro (node (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))) (node (node p1276 (node p1277 p1277)) (node (node p1276 (node p1277 p1277)) (node p1276 (node p1277 p1277)))))) (node p1276 (node p1277 p1277))) p1277 v0
            rw [op_c4 hn98 hn99 hn100 hy101]
            show v0 = v0
            rfl
          · have hn102 : ¬ c5 v2 (node p1000 (node p1001 p1001)) := by
              intro h
              obtain ⟨p1372, p1373, p1374, p1375, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm2 hm27 hm52 hm77 hn102]
            show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (op (node v2 (node p1000 (node p1001 p1001))) (op v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
            have hn103 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p1376, p1377, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p1378, p1379, p1380, p1381, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p1386, p1387, p1388, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p1389, p1390, p1391, p1392, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn103 hn104 hn105 hn106 hn107]
            show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (op (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
            have hn108 : ¬ c1 (node v2 (node p1000 (node p1001 p1001))) (node v0 v0) := by
              intro h
              obtain ⟨p1393, p1394, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c2 (node v2 (node p1000 (node p1001 p1001))) (node v0 v0) := by
              intro h
              obtain ⟨p1395, p1396, p1397, p1398, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn110 : ¬ c3 (node v2 (node p1000 (node p1001 p1001))) (node v0 v0) := by
              intro h
              obtain ⟨p1399, p1400, p1401, p1402, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c4 (node v2 (node p1000 (node p1001 p1001))) (node v0 v0) := by
              intro h
              obtain ⟨p1403, p1404, p1405, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c5 (node v2 (node p1000 (node p1001 p1001))) (node v0 v0) := by
              intro h
              obtain ⟨p1406, p1407, p1408, p1409, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn108 hn109 hn110 hn111 hn112]
            show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
            have hn113 : ¬ c1 (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) := by
              intro h
              obtain ⟨p1410, p1411, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c2 (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) := by
              intro h
              obtain ⟨p1412, p1413, p1414, p1415, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn115 : ¬ c3 (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) := by
              intro h
              obtain ⟨p1416, p1417, p1418, p1419, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn116 : ¬ c4 (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) := by
              intro h
              obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c5 (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) := by
              intro h
              obtain ⟨p1423, p1424, p1425, p1426, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn113 hn114 hn115 hn116 hn117]
            show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
            have hn118 : ¬ c1 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001)) := by
              intro h
              obtain ⟨p1427, p1428, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn119 : ¬ c2 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001)) := by
              intro h
              obtain ⟨p1429, p1430, p1431, p1432, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn120 : ¬ c3 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001)) := by
              intro h
              obtain ⟨p1433, p1434, p1435, p1436, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c4 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001)) := by
              intro h
              obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c5 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001)) := by
              intro h
              obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn118 hn119 hn120 hn121 hn122]
            show v0 = (op (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))))
            have hn123 : ¬ c1 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))) := by
              intro h
              obtain ⟨p1444, p1445, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn124 : ¬ c2 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))) := by
              intro h
              obtain ⟨p1446, p1447, p1448, p1449, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c3 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))) := by
              intro h
              obtain ⟨p1450, p1451, p1452, p1453, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy126 : c4 (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node (node (node v2 (node p1000 (node p1001 p1001))) (node v0 v0)) (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001))) := c4_intro (node (node (node p1000 (node p1001 p1001)) (node (node p1000 (node p1001 p1001)) (node p1000 (node p1001 p1001)))) p1001) (node v2 (node p1000 (node p1001 p1001))) v0
            rw [op_c4 hn123 hn124 hn125 hy126]
            show v0 = v0
            rfl
  · by_cases hm127 : c2 v1 v3
    · obtain ⟨p1457, p1458, p1459, p1460, ea127, eb127⟩ := c2_elim hm127
      have e127_0 : (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) = v1 := by grind
      subst e127_0
      have e127_1 : (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) p1460) = v3 := by grind
      subst e127_1
      rw [op_c2 hm1 hm127]
      show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (op (op v2 p1458) (op v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
      by_cases hm128 : c1 v2 p1458
      · obtain ⟨p1467, p1468, ea128, eb128⟩ := c1_elim hm128
        have e128_0 : (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) = v2 := by grind
        subst e128_0
        have e128_1 : (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) = p1458 := by grind
        subst e128_1
        rw [op_c1 hm128]
        show v0 = (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (op (node p1467 (node p1468 p1468)) (op v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))))
        have hn129 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1473, p1474, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn130 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1475, p1476, p1477, p1478, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn131 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn132 : ¬ c4 v0 v0 := by
          intro h
          obtain ⟨p1483, p1484, p1485, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn133 : ¬ c5 v0 v0 := by
          intro h
          obtain ⟨p1486, p1487, p1488, p1489, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn129 hn130 hn131 hn132 hn133]
        show v0 = (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (op (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))))
        have hn134 : ¬ c1 (node p1467 (node p1468 p1468)) (node v0 v0) := by
          intro h
          obtain ⟨p1490, p1491, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn135 : ¬ c2 (node p1467 (node p1468 p1468)) (node v0 v0) := by
          intro h
          obtain ⟨p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn136 : ¬ c3 (node p1467 (node p1468 p1468)) (node v0 v0) := by
          intro h
          obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn137 : ¬ c4 (node p1467 (node p1468 p1468)) (node v0 v0) := by
          intro h
          obtain ⟨p1500, p1501, p1502, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn138 : ¬ c5 (node p1467 (node p1468 p1468)) (node v0 v0) := by
          intro h
          obtain ⟨p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn134 hn135 hn136 hn137 hn138]
        show v0 = (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))))
        have hn139 : ¬ c1 (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) := by
          intro h
          obtain ⟨p1507, p1508, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn140 : ¬ c2 (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) := by
          intro h
          obtain ⟨p1509, p1510, p1511, p1512, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn141 : ¬ c3 (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) := by
          intro h
          obtain ⟨p1513, p1514, p1515, p1516, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm142 : c4 (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))
        · obtain ⟨p1517, p1518, p1519, ea142, eb142⟩ := c4_elim hm142
          have e142_0 : (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) = v0 := by grind
          subst e142_0
          have e142_1 : (node p1467 (node p1468 p1468)) = p1457 := by grind
          subst e142_1
          have e142_2 : (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) = p1517 := by grind
          subst e142_2
          have e142_3 : p1459 = p1518 := by grind
          subst e142_3
          have e142_4 : p1460 = p1519 := by grind
          subst e142_4
          rw [op_c4 hn139 hn140 hn141 hm142]
          show (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) = (op (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460))
          have hn143 : ¬ c1 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460 := by
            intro h
            obtain ⟨p1525, p1526, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c2 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460 := by
            intro h
            obtain ⟨p1527, p1528, p1529, p1530, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn145 : ¬ c3 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460 := by
            intro h
            obtain ⟨p1531, p1532, p1533, p1534, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c4 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460 := by
            intro h
            obtain ⟨p1535, p1536, p1537, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c5 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460 := by
            intro h
            obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn143 hn144 hn145 hn146 hn147]
          show (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) = (op (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460))
          have hn148 : ¬ c1 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460) := by
            intro h
            obtain ⟨p1542, p1543, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy149 : c2 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) p1460) := c2_intro (node p1467 (node p1468 p1468)) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) p1459 p1460
          rw [op_c2 hn148 hy149]
          show (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) = (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)
          rfl
        · have hn150 : ¬ c5 (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) := by
            intro h
            obtain ⟨p1548, p1549, p1550, p1551, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c4_intro (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node p1549 (node (node (node p1467 (node p1468 p1468)) (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) p1550)) p1460
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn139 hn140 hn141 hm142 hn150]
          show v0 = (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))))
          have hn151 : ¬ c1 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))) := by
            intro h
            obtain ⟨p1557, p1558, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c2 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))) := by
            intro h
            obtain ⟨p1559, p1560, p1561, p1562, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn153 : ¬ c3 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))) := by
            intro h
            obtain ⟨p1563, p1564, p1565, p1566, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c4 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))) := by
            intro h
            obtain ⟨p1567, p1568, p1569, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c5 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)))))) := by
            intro h
            obtain ⟨p1570, p1571, p1572, p1573, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn151 hn152 hn153 hn154 hn155]
          show v0 = (op (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))))
          have hn156 : ¬ c1 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))) := by
            intro h
            obtain ⟨p1574, p1575, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn157 : ¬ c2 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))) := by
            intro h
            obtain ⟨p1576, p1577, p1578, p1579, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c3 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))) := by
            intro h
            obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy159 : c4 (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node (node (node p1467 (node p1468 p1468)) (node v0 v0)) (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))))) := c4_intro (node (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468))))) (node p1467 (node p1468 p1468)) v0
          rw [op_c4 hn156 hn157 hn158 hy159]
          show v0 = v0
          rfl
      · by_cases hm160 : c2 v2 p1458
        · obtain ⟨p1587, p1588, p1589, p1590, ea160, eb160⟩ := c2_elim hm160
          have e160_0 : (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) = v2 := by grind
          subst e160_0
          have e160_1 : (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) = p1458 := by grind
          subst e160_1
          rw [op_c2 hm128 hm160]
          show v0 = (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (op p1588 (op v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))))
          have hn161 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1599, p1600, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1601, p1602, p1603, p1604, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1605, p1606, p1607, p1608, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1609, p1610, p1611, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn165 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p1612, p1613, p1614, p1615, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn161 hn162 hn163 hn164 hn165]
          show v0 = (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (op p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))))
          have hn166 : ¬ c1 p1588 (node v0 v0) := by
            intro h
            obtain ⟨p1616, p1617, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn167 : ¬ c2 p1588 (node v0 v0) := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn168 : ¬ c3 p1588 (node v0 v0) := by
            intro h
            obtain ⟨p1622, p1623, p1624, p1625, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn169 : ¬ c4 p1588 (node v0 v0) := by
            intro h
            obtain ⟨p1626, p1627, p1628, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn170 : ¬ c5 p1588 (node v0 v0) := by
            intro h
            obtain ⟨p1629, p1630, p1631, p1632, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn166 hn167 hn168 hn169 hn170]
          show v0 = (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))))
          have hn171 : ¬ c1 (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) := by
            intro h
            obtain ⟨p1633, p1634, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn172 : ¬ c2 (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) := by
            intro h
            obtain ⟨p1635, p1636, p1637, p1638, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn173 : ¬ c3 (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) := by
            intro h
            obtain ⟨p1639, p1640, p1641, p1642, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm174 : c4 (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))
          · obtain ⟨p1643, p1644, p1645, ea174, eb174⟩ := c4_elim hm174
            have e174_0 : (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) = v0 := by grind
            subst e174_0
            have e174_1 : p1588 = p1457 := by grind
            subst e174_1
            have e174_2 : (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) = p1643 := by grind
            subst e174_2
            have e174_3 : p1459 = p1644 := by grind
            subst e174_3
            have e174_4 : p1460 = p1645 := by grind
            subst e174_4
            rw [op_c4 hn171 hn172 hn173 hm174]
            show (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) = (op (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460))
            have hn175 : ¬ c1 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460 := by
              intro h
              obtain ⟨p1653, p1654, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn176 : ¬ c2 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460 := by
              intro h
              obtain ⟨p1655, p1656, p1657, p1658, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c3 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460 := by
              intro h
              obtain ⟨p1659, p1660, p1661, p1662, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c4 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460 := by
              intro h
              obtain ⟨p1663, p1664, p1665, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c5 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460 := by
              intro h
              obtain ⟨p1666, p1667, p1668, p1669, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn175 hn176 hn177 hn178 hn179]
            show (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) = (op (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460))
            have hn180 : ¬ c1 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460) := by
              intro h
              obtain ⟨p1670, p1671, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy181 : c2 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1460) := c2_intro p1588 (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) p1459 p1460
            rw [op_c2 hn180 hy181]
            show (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) = (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)
            rfl
          · have hn182 : ¬ c5 (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) := by
              intro h
              obtain ⟨p1676, p1677, p1678, p1679, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node p1677 (node (node p1588 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) p1678)) p1460
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn171 hn172 hn173 hm174 hn182]
            show v0 = (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))))
            have hn183 : ¬ c1 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))) := by
              intro h
              obtain ⟨p1687, p1688, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn184 : ¬ c2 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))) := by
              intro h
              obtain ⟨p1689, p1690, p1691, p1692, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn185 : ¬ c3 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))) := by
              intro h
              obtain ⟨p1693, p1694, p1695, p1696, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn186 : ¬ c4 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))) := by
              intro h
              obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c5 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590)))))) := by
              intro h
              obtain ⟨p1700, p1701, p1702, p1703, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn183 hn184 hn185 hn186 hn187]
            show v0 = (op (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))))
            have hn188 : ¬ c1 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))) := by
              intro h
              obtain ⟨p1704, p1705, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn189 : ¬ c2 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))) := by
              intro h
              obtain ⟨p1706, p1707, p1708, p1709, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn190 : ¬ c3 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))) := by
              intro h
              obtain ⟨p1710, p1711, p1712, p1713, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy191 : c4 (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) (node (node p1588 (node v0 v0)) (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))))) := c4_intro (node (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590) (node (node (node p1587 (node p1588 p1588)) (node (node p1589 (node p1590 p1590)) (node p1587 (node p1588 p1588)))) p1590))))) p1588 v0
            rw [op_c4 hn188 hn189 hn190 hy191]
            show v0 = v0
            rfl
        · by_cases hm192 : c3 v2 p1458
          · obtain ⟨p1717, p1718, p1719, p1720, ea192, eb192⟩ := c3_elim hm192
            have e192_0 : (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) = v2 := by grind
            subst e192_0
            have e192_1 : (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) = p1458 := by grind
            subst e192_1
            rw [op_c3 hm128 hm160 hm192]
            show v0 = (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (op p1720 (op v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))))
            have hn193 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p1733, p1734, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn194 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p1735, p1736, p1737, p1738, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn195 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p1739, p1740, p1741, p1742, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p1743, p1744, p1745, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn197 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p1746, p1747, p1748, p1749, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn193 hn194 hn195 hn196 hn197]
            show v0 = (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (op p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))))
            have hn198 : ¬ c1 p1720 (node v0 v0) := by
              intro h
              obtain ⟨p1750, p1751, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn199 : ¬ c2 p1720 (node v0 v0) := by
              intro h
              obtain ⟨p1752, p1753, p1754, p1755, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn200 : ¬ c3 p1720 (node v0 v0) := by
              intro h
              obtain ⟨p1756, p1757, p1758, p1759, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn201 : ¬ c4 p1720 (node v0 v0) := by
              intro h
              obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn202 : ¬ c5 p1720 (node v0 v0) := by
              intro h
              obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn198 hn199 hn200 hn201 hn202]
            show v0 = (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))))
            have hn203 : ¬ c1 (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) := by
              intro h
              obtain ⟨p1767, p1768, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn204 : ¬ c2 (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) := by
              intro h
              obtain ⟨p1769, p1770, p1771, p1772, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn205 : ¬ c3 (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) := by
              intro h
              obtain ⟨p1773, p1774, p1775, p1776, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm206 : c4 (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))
            · obtain ⟨p1777, p1778, p1779, ea206, eb206⟩ := c4_elim hm206
              have e206_0 : (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) = v0 := by grind
              subst e206_0
              have e206_1 : p1720 = p1457 := by grind
              subst e206_1
              have e206_2 : (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) = p1777 := by grind
              subst e206_2
              have e206_3 : p1459 = p1778 := by grind
              subst e206_3
              have e206_4 : p1460 = p1779 := by grind
              subst e206_4
              rw [op_c4 hn203 hn204 hn205 hm206]
              show (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) = (op (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460))
              have hn207 : ¬ c1 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460 := by
                intro h
                obtain ⟨p1791, p1792, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn208 : ¬ c2 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460 := by
                intro h
                obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn209 : ¬ c3 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460 := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn210 : ¬ c4 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460 := by
                intro h
                obtain ⟨p1801, p1802, p1803, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c5 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460 := by
                intro h
                obtain ⟨p1804, p1805, p1806, p1807, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn207 hn208 hn209 hn210 hn211]
              show (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) = (op (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460))
              have hn212 : ¬ c1 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460) := by
                intro h
                obtain ⟨p1808, p1809, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy213 : c2 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1460) := c2_intro p1720 (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) p1459 p1460
              rw [op_c2 hn212 hy213]
              show (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) = (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)
              rfl
            · have hn214 : ¬ c5 (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) := by
                intro h
                obtain ⟨p1814, p1815, p1816, p1817, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node p1815 (node (node p1720 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) p1816)) p1460
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn203 hn204 hn205 hm206 hn214]
              show v0 = (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))))
              have hn215 : ¬ c1 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))) := by
                intro h
                obtain ⟨p1829, p1830, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn216 : ¬ c2 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))) := by
                intro h
                obtain ⟨p1831, p1832, p1833, p1834, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn217 : ¬ c3 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))) := by
                intro h
                obtain ⟨p1835, p1836, p1837, p1838, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn218 : ¬ c4 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))) := by
                intro h
                obtain ⟨p1839, p1840, p1841, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn219 : ¬ c5 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719)))))) := by
                intro h
                obtain ⟨p1842, p1843, p1844, p1845, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn215 hn216 hn217 hn218 hn219]
              show v0 = (op (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))))
              have hn220 : ¬ c1 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))) := by
                intro h
                obtain ⟨p1846, p1847, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn221 : ¬ c2 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))) := by
                intro h
                obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c3 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))) := by
                intro h
                obtain ⟨p1852, p1853, p1854, p1855, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy223 : c4 (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) (node (node p1720 (node v0 v0)) (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))))) := c4_intro (node (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719) (node (node (node (node (node p1717 (node p1718 p1718)) (node p1719 p1719)) (node p1720 p1720)) p1718) p1719))))) p1720 v0
              rw [op_c4 hn220 hn221 hn222 hy223]
              show v0 = v0
              rfl
          · by_cases hm224 : c4 v2 p1458
            · obtain ⟨p1859, p1860, p1861, ea224, eb224⟩ := c4_elim hm224
              have e224_0 : (node v2 (node (node p1860 (node p1861 p1861)) v2)) = p1458 := by grind
              subst e224_0
              have e224_1 : v2 = p1859 := by grind
              subst e224_1
              rw [op_c4 hm128 hm160 hm192 hm224]
              show v0 = (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (op p1861 (op v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))))
              have hn225 : ¬ c1 v0 v0 := by
                intro h
                obtain ⟨p1877, p1878, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn226 : ¬ c2 v0 v0 := by
                intro h
                obtain ⟨p1879, p1880, p1881, p1882, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn227 : ¬ c3 v0 v0 := by
                intro h
                obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn228 : ¬ c4 v0 v0 := by
                intro h
                obtain ⟨p1887, p1888, p1889, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn229 : ¬ c5 v0 v0 := by
                intro h
                obtain ⟨p1890, p1891, p1892, p1893, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn225 hn226 hn227 hn228 hn229]
              show v0 = (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (op p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))))
              have hn230 : ¬ c1 p1861 (node v0 v0) := by
                intro h
                obtain ⟨p1894, p1895, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn231 : ¬ c2 p1861 (node v0 v0) := by
                intro h
                obtain ⟨p1896, p1897, p1898, p1899, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn232 : ¬ c3 p1861 (node v0 v0) := by
                intro h
                obtain ⟨p1900, p1901, p1902, p1903, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn233 : ¬ c4 p1861 (node v0 v0) := by
                intro h
                obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn234 : ¬ c5 p1861 (node v0 v0) := by
                intro h
                obtain ⟨p1907, p1908, p1909, p1910, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn230 hn231 hn232 hn233 hn234]
              show v0 = (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))))
              have hn235 : ¬ c1 (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) := by
                intro h
                obtain ⟨p1911, p1912, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn236 : ¬ c2 (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) := by
                intro h
                obtain ⟨p1913, p1914, p1915, p1916, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn237 : ¬ c3 (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) := by
                intro h
                obtain ⟨p1917, p1918, p1919, p1920, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm238 : c4 (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))
              · obtain ⟨p1921, p1922, p1923, ea238, eb238⟩ := c4_elim hm238
                have e238_0 : (node v2 (node (node p1860 (node p1861 p1861)) v2)) = v0 := by grind
                subst e238_0
                have e238_1 : p1861 = p1457 := by grind
                subst e238_1
                have e238_2 : (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) = p1921 := by grind
                subst e238_2
                have e238_3 : p1459 = p1922 := by grind
                subst e238_3
                have e238_4 : p1460 = p1923 := by grind
                subst e238_4
                rw [op_c4 hn235 hn236 hn237 hm238]
                show (node v2 (node (node p1860 (node p1861 p1861)) v2)) = (op (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460))
                have hn239 : ¬ c1 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460 := by
                  intro h
                  obtain ⟨p1939, p1940, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn240 : ¬ c2 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460 := by
                  intro h
                  obtain ⟨p1941, p1942, p1943, p1944, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn241 : ¬ c3 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460 := by
                  intro h
                  obtain ⟨p1945, p1946, p1947, p1948, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn242 : ¬ c4 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460 := by
                  intro h
                  obtain ⟨p1949, p1950, p1951, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn243 : ¬ c5 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460 := by
                  intro h
                  obtain ⟨p1952, p1953, p1954, p1955, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn239 hn240 hn241 hn242 hn243]
                show (node v2 (node (node p1860 (node p1861 p1861)) v2)) = (op (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460))
                have hn244 : ¬ c1 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460) := by
                  intro h
                  obtain ⟨p1956, p1957, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy245 : c2 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1460) := c2_intro p1861 (node v2 (node (node p1860 (node p1861 p1861)) v2)) p1459 p1460
                rw [op_c2 hn244 hy245]
                show (node v2 (node (node p1860 (node p1861 p1861)) v2)) = (node v2 (node (node p1860 (node p1861 p1861)) v2))
                rfl
              · have hn246 : ¬ c5 (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) := by
                  intro h
                  obtain ⟨p1962, p1963, p1964, p1965, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node p1963 (node (node p1861 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) p1964)) p1460
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn235 hn236 hn237 hm238 hn246]
                show v0 = (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))))
                have hn247 : ¬ c1 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))) := by
                  intro h
                  obtain ⟨p1981, p1982, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn248 : ¬ c2 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))) := by
                  intro h
                  obtain ⟨p1983, p1984, p1985, p1986, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn249 : ¬ c3 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))) := by
                  intro h
                  obtain ⟨p1987, p1988, p1989, p1990, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn250 : ¬ c4 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))) := by
                  intro h
                  obtain ⟨p1991, p1992, p1993, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn251 : ¬ c5 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2))))))) := by
                  intro h
                  obtain ⟨p1994, p1995, p1996, p1997, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn247 hn248 hn249 hn250 hn251]
                show v0 = (op (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))))
                have hn252 : ¬ c1 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))) := by
                  intro h
                  obtain ⟨p1998, p1999, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn253 : ¬ c2 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))) := by
                  intro h
                  obtain ⟨p2000, p2001, p2002, p2003, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn254 : ¬ c3 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))) := by
                  intro h
                  obtain ⟨p2004, p2005, p2006, p2007, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy255 : c4 (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) (node (node p1861 (node v0 v0)) (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))))) := c4_intro (node (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))) (node (node p1459 (node p1460 p1460)) (node p1457 (node (node v2 (node (node p1860 (node p1861 p1861)) v2)) (node v2 (node (node p1860 (node p1861 p1861)) v2)))))) p1861 v0
                rw [op_c4 hn252 hn253 hn254 hy255]
                show v0 = v0
                rfl
            · have hn256 : ¬ c5 v2 p1458 := by
                intro h
                obtain ⟨p2011, p2012, p2013, p2014, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro v2 (node p2012 (node v2 p2013)) p2014
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm128 hm160 hm192 hm224 hn256]
              show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (op (node v2 p1458) (op v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
              have hn257 : ¬ c1 v0 v0 := by
                intro h
                obtain ⟨p2030, p2031, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn258 : ¬ c2 v0 v0 := by
                intro h
                obtain ⟨p2032, p2033, p2034, p2035, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn259 : ¬ c3 v0 v0 := by
                intro h
                obtain ⟨p2036, p2037, p2038, p2039, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c4 v0 v0 := by
                intro h
                obtain ⟨p2040, p2041, p2042, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn261 : ¬ c5 v0 v0 := by
                intro h
                obtain ⟨p2043, p2044, p2045, p2046, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn257 hn258 hn259 hn260 hn261]
              show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (op (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
              have hn262 : ¬ c1 (node v2 p1458) (node v0 v0) := by
                intro h
                obtain ⟨p2047, p2048, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn263 : ¬ c2 (node v2 p1458) (node v0 v0) := by
                intro h
                obtain ⟨p2049, p2050, p2051, p2052, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn264 : ¬ c3 (node v2 p1458) (node v0 v0) := by
                intro h
                obtain ⟨p2053, p2054, p2055, p2056, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn265 : ¬ c4 (node v2 p1458) (node v0 v0) := by
                intro h
                obtain ⟨p2057, p2058, p2059, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c5 (node v2 p1458) (node v0 v0) := by
                intro h
                obtain ⟨p2060, p2061, p2062, p2063, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn262 hn263 hn264 hn265 hn266]
              show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
              have hn267 : ¬ c1 (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) := by
                intro h
                obtain ⟨p2064, p2065, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn268 : ¬ c2 (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) := by
                intro h
                obtain ⟨p2066, p2067, p2068, p2069, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c3 (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) := by
                intro h
                obtain ⟨p2070, p2071, p2072, p2073, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm270 : c4 (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))
              · obtain ⟨p2074, p2075, p2076, ea270, eb270⟩ := c4_elim hm270
                have e270_0 : (node v2 v0) = p1457 := by grind
                subst e270_0
                have e270_1 : v0 = p1458 := by grind
                subst e270_1
                have e270_2 : (node (node v2 v0) (node v0 v0)) = p2074 := by grind
                subst e270_2
                have e270_3 : p1459 = p2075 := by grind
                subst e270_3
                have e270_4 : p1460 = p2076 := by grind
                subst e270_4
                rw [op_c4 hn267 hn268 hn269 hm270]
                show v0 = (op (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) (op (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460))
                have hn271 : ¬ c1 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460 := by
                  intro h
                  obtain ⟨p2095, p2096, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn272 : ¬ c2 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460 := by
                  intro h
                  obtain ⟨p2097, p2098, p2099, p2100, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn273 : ¬ c3 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460 := by
                  intro h
                  obtain ⟨p2101, p2102, p2103, p2104, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn274 : ¬ c4 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460 := by
                  intro h
                  obtain ⟨p2105, p2106, p2107, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn275 : ¬ c5 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460 := by
                  intro h
                  obtain ⟨p2108, p2109, p2110, p2111, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn271 hn272 hn273 hn274 hn275]
                show v0 = (op (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) (node (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460))
                have hn276 : ¬ c1 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) (node (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460) := by
                  intro h
                  obtain ⟨p2112, p2113, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy277 : c2 (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) (node (node (node (node v2 v0) (node v0 v0)) (node (node p1459 (node p1460 p1460)) (node (node v2 v0) (node v0 v0)))) p1460) := c2_intro (node v2 v0) v0 p1459 p1460
                rw [op_c2 hn276 hy277]
                show v0 = v0
                rfl
              · have hn278 : ¬ c5 (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) := by
                  intro h
                  obtain ⟨p2118, p2119, p2120, p2121, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro (node (node v2 v0) (node v0 v0)) (node p2119 (node (node (node v2 v0) (node v0 v0)) p2120)) p1460
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn267 hn268 hn269 hm270 hn278]
                show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
                have hn279 : ¬ c1 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))) := by
                  intro h
                  obtain ⟨p2140, p2141, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn280 : ¬ c2 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))) := by
                  intro h
                  obtain ⟨p2142, p2143, p2144, p2145, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn281 : ¬ c3 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))) := by
                  intro h
                  obtain ⟨p2146, p2147, p2148, p2149, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn282 : ¬ c4 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))) := by
                  intro h
                  obtain ⟨p2150, p2151, p2152, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn283 : ¬ c5 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458))))) := by
                  intro h
                  obtain ⟨p2153, p2154, p2155, p2156, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn279 hn280 hn281 hn282 hn283]
                show v0 = (op (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))))
                have hn284 : ¬ c1 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))) := by
                  intro h
                  obtain ⟨p2157, p2158, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn285 : ¬ c2 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))) := by
                  intro h
                  obtain ⟨p2159, p2160, p2161, p2162, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn286 : ¬ c3 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))) := by
                  intro h
                  obtain ⟨p2163, p2164, p2165, p2166, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy287 : c4 (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node (node (node v2 p1458) (node v0 v0)) (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))))) := c4_intro (node (node p1457 (node p1458 p1458)) (node (node p1459 (node p1460 p1460)) (node p1457 (node p1458 p1458)))) (node v2 p1458) v0
                rw [op_c4 hn284 hn285 hn286 hy287]
                show v0 = v0
                rfl
    · by_cases hm288 : c3 v1 v3
      · obtain ⟨p2170, p2171, p2172, p2173, ea288, eb288⟩ := c3_elim hm288
        have e288_0 : (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) = v1 := by grind
        subst e288_0
        have e288_1 : (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) p2172) = v3 := by grind
        subst e288_1
        rw [op_c3 hm1 hm127 hm288]
        show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (op (op v2 p2173) (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
        by_cases hm289 : c1 v2 p2173
        · obtain ⟨p2184, p2185, ea289, eb289⟩ := c1_elim hm289
          have e289_0 : (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) = v2 := by grind
          subst e289_0
          have e289_1 : (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) = p2173 := by grind
          subst e289_1
          rw [op_c1 hm289]
          show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (op (node p2184 (node p2185 p2185)) (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))))
          have hn290 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p2194, p2195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn291 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p2196, p2197, p2198, p2199, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn292 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p2200, p2201, p2202, p2203, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn293 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p2204, p2205, p2206, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn294 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p2207, p2208, p2209, p2210, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn290 hn291 hn292 hn293 hn294]
          show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (op (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))))
          have hn295 : ¬ c1 (node p2184 (node p2185 p2185)) (node v0 v0) := by
            intro h
            obtain ⟨p2211, p2212, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn296 : ¬ c2 (node p2184 (node p2185 p2185)) (node v0 v0) := by
            intro h
            obtain ⟨p2213, p2214, p2215, p2216, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn297 : ¬ c3 (node p2184 (node p2185 p2185)) (node v0 v0) := by
            intro h
            obtain ⟨p2217, p2218, p2219, p2220, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn298 : ¬ c4 (node p2184 (node p2185 p2185)) (node v0 v0) := by
            intro h
            obtain ⟨p2221, p2222, p2223, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn299 : ¬ c5 (node p2184 (node p2185 p2185)) (node v0 v0) := by
            intro h
            obtain ⟨p2224, p2225, p2226, p2227, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn295 hn296 hn297 hn298 hn299]
          show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))))
          have hn300 : ¬ c1 (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) := by
            intro h
            obtain ⟨p2228, p2229, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn301 : ¬ c2 (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) := by
            intro h
            obtain ⟨p2230, p2231, p2232, p2233, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn302 : ¬ c3 (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) := by
            intro h
            obtain ⟨p2234, p2235, p2236, p2237, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn303 : ¬ c4 (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) := by
            intro h
            obtain ⟨p2238, p2239, p2240, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn304 : ¬ c5 (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) := by
            intro h
            obtain ⟨p2241, p2242, p2243, p2244, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn300 hn301 hn302 hn303 hn304]
          show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))))
          have hn305 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171)) := by
            intro h
            obtain ⟨p2245, p2246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn306 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171)) := by
            intro h
            obtain ⟨p2247, p2248, p2249, p2250, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn307 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171)) := by
            intro h
            obtain ⟨p2251, p2252, p2253, p2254, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn308 : ¬ c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171)) := by
            intro h
            obtain ⟨p2255, p2256, p2257, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn309 : ¬ c5 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171)) := by
            intro h
            obtain ⟨p2258, p2259, p2260, p2261, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn305 hn306 hn307 hn308 hn309]
          show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))))
          have hn310 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))) := by
            intro h
            obtain ⟨p2262, p2263, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn311 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))) := by
            intro h
            obtain ⟨p2264, p2265, p2266, p2267, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn312 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))) := by
            intro h
            obtain ⟨p2268, p2269, p2270, p2271, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy313 : c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node (node (node p2184 (node p2185 p2185)) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171))) := c4_intro (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185) (node (node (node (node p2184 (node p2185 p2185)) (node (node p2184 (node p2185 p2185)) (node p2184 (node p2185 p2185)))) p2185) p2185))) p2171) (node p2184 (node p2185 p2185)) v0
          rw [op_c4 hn310 hn311 hn312 hy313]
          show v0 = v0
          rfl
        · by_cases hm314 : c2 v2 p2173
          · obtain ⟨p2275, p2276, p2277, p2278, ea314, eb314⟩ := c2_elim hm314
            have e314_0 : (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) = v2 := by grind
            subst e314_0
            have e314_1 : (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) = p2173 := by grind
            subst e314_1
            rw [op_c2 hm289 hm314]
            show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (op p2276 (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))))
            have hn315 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p2291, p2292, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn316 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p2293, p2294, p2295, p2296, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn317 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p2297, p2298, p2299, p2300, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn318 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p2301, p2302, p2303, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn319 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p2304, p2305, p2306, p2307, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn315 hn316 hn317 hn318 hn319]
            show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (op p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))))
            have hn320 : ¬ c1 p2276 (node v0 v0) := by
              intro h
              obtain ⟨p2308, p2309, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn321 : ¬ c2 p2276 (node v0 v0) := by
              intro h
              obtain ⟨p2310, p2311, p2312, p2313, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn322 : ¬ c3 p2276 (node v0 v0) := by
              intro h
              obtain ⟨p2314, p2315, p2316, p2317, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn323 : ¬ c4 p2276 (node v0 v0) := by
              intro h
              obtain ⟨p2318, p2319, p2320, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn324 : ¬ c5 p2276 (node v0 v0) := by
              intro h
              obtain ⟨p2321, p2322, p2323, p2324, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn320 hn321 hn322 hn323 hn324]
            show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))))
            have hn325 : ¬ c1 (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) := by
              intro h
              obtain ⟨p2325, p2326, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn326 : ¬ c2 (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) := by
              intro h
              obtain ⟨p2327, p2328, p2329, p2330, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn327 : ¬ c3 (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) := by
              intro h
              obtain ⟨p2331, p2332, p2333, p2334, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn328 : ¬ c4 (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) := by
              intro h
              obtain ⟨p2335, p2336, p2337, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn329 : ¬ c5 (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) := by
              intro h
              obtain ⟨p2338, p2339, p2340, p2341, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn325 hn326 hn327 hn328 hn329]
            show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))))
            have hn330 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171)) := by
              intro h
              obtain ⟨p2342, p2343, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn331 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171)) := by
              intro h
              obtain ⟨p2344, p2345, p2346, p2347, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn332 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171)) := by
              intro h
              obtain ⟨p2348, p2349, p2350, p2351, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn333 : ¬ c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171)) := by
              intro h
              obtain ⟨p2352, p2353, p2354, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn334 : ¬ c5 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171)) := by
              intro h
              obtain ⟨p2355, p2356, p2357, p2358, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn330 hn331 hn332 hn333 hn334]
            show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))))
            have hn335 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))) := by
              intro h
              obtain ⟨p2359, p2360, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn336 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))) := by
              intro h
              obtain ⟨p2361, p2362, p2363, p2364, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn337 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))) := by
              intro h
              obtain ⟨p2365, p2366, p2367, p2368, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy338 : c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) (node (node p2276 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171))) := c4_intro (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278) (node (node (node p2275 (node p2276 p2276)) (node (node p2277 (node p2278 p2278)) (node p2275 (node p2276 p2276)))) p2278))) p2171) p2276 v0
            rw [op_c4 hn335 hn336 hn337 hy338]
            show v0 = v0
            rfl
          · by_cases hm339 : c3 v2 p2173
            · obtain ⟨p2372, p2373, p2374, p2375, ea339, eb339⟩ := c3_elim hm339
              have e339_0 : (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) = v2 := by grind
              subst e339_0
              have e339_1 : (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) = p2173 := by grind
              subst e339_1
              rw [op_c3 hm289 hm314 hm339]
              show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (op p2375 (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))))
              have hn340 : ¬ c1 v0 v0 := by
                intro h
                obtain ⟨p2392, p2393, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn341 : ¬ c2 v0 v0 := by
                intro h
                obtain ⟨p2394, p2395, p2396, p2397, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn342 : ¬ c3 v0 v0 := by
                intro h
                obtain ⟨p2398, p2399, p2400, p2401, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn343 : ¬ c4 v0 v0 := by
                intro h
                obtain ⟨p2402, p2403, p2404, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn344 : ¬ c5 v0 v0 := by
                intro h
                obtain ⟨p2405, p2406, p2407, p2408, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn340 hn341 hn342 hn343 hn344]
              show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (op p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))))
              have hn345 : ¬ c1 p2375 (node v0 v0) := by
                intro h
                obtain ⟨p2409, p2410, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn346 : ¬ c2 p2375 (node v0 v0) := by
                intro h
                obtain ⟨p2411, p2412, p2413, p2414, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn347 : ¬ c3 p2375 (node v0 v0) := by
                intro h
                obtain ⟨p2415, p2416, p2417, p2418, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn348 : ¬ c4 p2375 (node v0 v0) := by
                intro h
                obtain ⟨p2419, p2420, p2421, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn349 : ¬ c5 p2375 (node v0 v0) := by
                intro h
                obtain ⟨p2422, p2423, p2424, p2425, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn345 hn346 hn347 hn348 hn349]
              show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))))
              have hn350 : ¬ c1 (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) := by
                intro h
                obtain ⟨p2426, p2427, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn351 : ¬ c2 (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) := by
                intro h
                obtain ⟨p2428, p2429, p2430, p2431, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn352 : ¬ c3 (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) := by
                intro h
                obtain ⟨p2432, p2433, p2434, p2435, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn353 : ¬ c4 (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) := by
                intro h
                obtain ⟨p2436, p2437, p2438, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn354 : ¬ c5 (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) := by
                intro h
                obtain ⟨p2439, p2440, p2441, p2442, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn350 hn351 hn352 hn353 hn354]
              show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))))
              have hn355 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171)) := by
                intro h
                obtain ⟨p2443, p2444, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn356 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171)) := by
                intro h
                obtain ⟨p2445, p2446, p2447, p2448, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn357 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171)) := by
                intro h
                obtain ⟨p2449, p2450, p2451, p2452, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn358 : ¬ c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171)) := by
                intro h
                obtain ⟨p2453, p2454, p2455, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn359 : ¬ c5 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171)) := by
                intro h
                obtain ⟨p2456, p2457, p2458, p2459, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn355 hn356 hn357 hn358 hn359]
              show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))))
              have hn360 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))) := by
                intro h
                obtain ⟨p2460, p2461, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn361 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))) := by
                intro h
                obtain ⟨p2462, p2463, p2464, p2465, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn362 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))) := by
                intro h
                obtain ⟨p2466, p2467, p2468, p2469, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy363 : c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) (node (node p2375 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171))) := c4_intro (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374) (node (node (node (node (node p2372 (node p2373 p2373)) (node p2374 p2374)) (node p2375 p2375)) p2373) p2374))) p2171) p2375 v0
              rw [op_c4 hn360 hn361 hn362 hy363]
              show v0 = v0
              rfl
            · by_cases hm364 : c4 v2 p2173
              · obtain ⟨p2473, p2474, p2475, ea364, eb364⟩ := c4_elim hm364
                have e364_0 : (node v2 (node (node p2474 (node p2475 p2475)) v2)) = p2173 := by grind
                subst e364_0
                have e364_1 : v2 = p2473 := by grind
                subst e364_1
                rw [op_c4 hm289 hm314 hm339 hm364]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (op p2475 (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))))
                have hn365 : ¬ c1 v0 v0 := by
                  intro h
                  obtain ⟨p2495, p2496, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn366 : ¬ c2 v0 v0 := by
                  intro h
                  obtain ⟨p2497, p2498, p2499, p2500, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn367 : ¬ c3 v0 v0 := by
                  intro h
                  obtain ⟨p2501, p2502, p2503, p2504, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn368 : ¬ c4 v0 v0 := by
                  intro h
                  obtain ⟨p2505, p2506, p2507, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn369 : ¬ c5 v0 v0 := by
                  intro h
                  obtain ⟨p2508, p2509, p2510, p2511, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn365 hn366 hn367 hn368 hn369]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (op p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))))
                have hn370 : ¬ c1 p2475 (node v0 v0) := by
                  intro h
                  obtain ⟨p2512, p2513, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn371 : ¬ c2 p2475 (node v0 v0) := by
                  intro h
                  obtain ⟨p2514, p2515, p2516, p2517, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn372 : ¬ c3 p2475 (node v0 v0) := by
                  intro h
                  obtain ⟨p2518, p2519, p2520, p2521, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn373 : ¬ c4 p2475 (node v0 v0) := by
                  intro h
                  obtain ⟨p2522, p2523, p2524, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn374 : ¬ c5 p2475 (node v0 v0) := by
                  intro h
                  obtain ⟨p2525, p2526, p2527, p2528, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn370 hn371 hn372 hn373 hn374]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))))
                have hn375 : ¬ c1 (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) := by
                  intro h
                  obtain ⟨p2529, p2530, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn376 : ¬ c2 (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) := by
                  intro h
                  obtain ⟨p2531, p2532, p2533, p2534, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn377 : ¬ c3 (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) := by
                  intro h
                  obtain ⟨p2535, p2536, p2537, p2538, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn378 : ¬ c4 (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) := by
                  intro h
                  obtain ⟨p2539, p2540, p2541, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn379 : ¬ c5 (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) := by
                  intro h
                  obtain ⟨p2542, p2543, p2544, p2545, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn375 hn376 hn377 hn378 hn379]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))))
                have hn380 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171)) := by
                  intro h
                  obtain ⟨p2546, p2547, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn381 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171)) := by
                  intro h
                  obtain ⟨p2548, p2549, p2550, p2551, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn382 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171)) := by
                  intro h
                  obtain ⟨p2552, p2553, p2554, p2555, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn383 : ¬ c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171)) := by
                  intro h
                  obtain ⟨p2556, p2557, p2558, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn384 : ¬ c5 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171)) := by
                  intro h
                  obtain ⟨p2559, p2560, p2561, p2562, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn380 hn381 hn382 hn383 hn384]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))))
                have hn385 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))) := by
                  intro h
                  obtain ⟨p2563, p2564, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn386 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))) := by
                  intro h
                  obtain ⟨p2565, p2566, p2567, p2568, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn387 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))) := by
                  intro h
                  obtain ⟨p2569, p2570, p2571, p2572, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy388 : c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) (node (node p2475 (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171))) := c4_intro (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node (node v2 (node (node p2474 (node p2475 p2475)) v2)) (node v2 (node (node p2474 (node p2475 p2475)) v2)))) p2171) p2475 v0
                rw [op_c4 hn385 hn386 hn387 hy388]
                show v0 = v0
                rfl
              · have hn389 : ¬ c5 v2 p2173 := by
                  intro h
                  obtain ⟨p2576, p2577, p2578, p2579, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro v2 (node p2577 (node v2 p2578)) p2579
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hm289 hm314 hm339 hm364 hn389]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (op (node v2 p2173) (op v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
                have hn390 : ¬ c1 v0 v0 := by
                  intro h
                  obtain ⟨p2599, p2600, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn391 : ¬ c2 v0 v0 := by
                  intro h
                  obtain ⟨p2601, p2602, p2603, p2604, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn392 : ¬ c3 v0 v0 := by
                  intro h
                  obtain ⟨p2605, p2606, p2607, p2608, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn393 : ¬ c4 v0 v0 := by
                  intro h
                  obtain ⟨p2609, p2610, p2611, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn394 : ¬ c5 v0 v0 := by
                  intro h
                  obtain ⟨p2612, p2613, p2614, p2615, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn390 hn391 hn392 hn393 hn394]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (op (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
                have hn395 : ¬ c1 (node v2 p2173) (node v0 v0) := by
                  intro h
                  obtain ⟨p2616, p2617, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn396 : ¬ c2 (node v2 p2173) (node v0 v0) := by
                  intro h
                  obtain ⟨p2618, p2619, p2620, p2621, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn397 : ¬ c3 (node v2 p2173) (node v0 v0) := by
                  intro h
                  obtain ⟨p2622, p2623, p2624, p2625, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn398 : ¬ c4 (node v2 p2173) (node v0 v0) := by
                  intro h
                  obtain ⟨p2626, p2627, p2628, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn399 : ¬ c5 (node v2 p2173) (node v0 v0) := by
                  intro h
                  obtain ⟨p2629, p2630, p2631, p2632, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn395 hn396 hn397 hn398 hn399]
                show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
                have hn400 : ¬ c1 (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) := by
                  intro h
                  obtain ⟨p2633, p2634, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn401 : ¬ c2 (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) := by
                  intro h
                  obtain ⟨p2635, p2636, p2637, p2638, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm402 : c3 (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)
                · obtain ⟨p2639, p2640, p2641, p2642, ea402, eb402⟩ := c3_elim hm402
                  have e402_0 : (node p2172 p2172) = v0 := by grind
                  subst e402_0
                  have e402_1 : (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) = v2 := by grind
                  subst e402_1
                  have e402_2 : (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) = p2170 := by grind
                  subst e402_2
                  have e402_3 : (node p2172 p2172) = p2173 := by grind
                  subst e402_3
                  have e402_4 : (node (node p2172 p2172) (node p2172 p2172)) = p2640 := by grind
                  subst e402_4
                  have e402_5 : p2171 = p2641 := by grind
                  subst e402_5
                  have e402_6 : p2172 = p2642 := by grind
                  subst e402_6
                  rw [op_c3 hn400 hn401 hm402]
                  show (node p2172 p2172) = (op (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) (op (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172))
                  have hn403 : ¬ c1 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172 := by
                    intro h
                    obtain ⟨p2666, p2667, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn404 : ¬ c2 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172 := by
                    intro h
                    obtain ⟨p2668, p2669, p2670, p2671, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn405 : ¬ c3 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172 := by
                    intro h
                    obtain ⟨p2672, p2673, p2674, p2675, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn406 : ¬ c4 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172 := by
                    intro h
                    obtain ⟨p2676, p2677, p2678, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn407 : ¬ c5 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172 := by
                    intro h
                    obtain ⟨p2679, p2680, p2681, p2682, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn403 hn404 hn405 hn406 hn407]
                  show (node p2172 p2172) = (op (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) (node (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172))
                  have hn408 : ¬ c1 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) (node (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172) := by
                    intro h
                    obtain ⟨p2683, p2684, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn409 : ¬ c2 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) (node (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172) := by
                    intro h
                    obtain ⟨p2685, p2686, p2687, p2688, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy410 : c3 (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) (node (node (node (node (node (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) (node p2171 p2171)) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) p2171) p2172) := c3_intro (node p2639 (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172)))) p2171 p2172 (node p2172 p2172)
                  rw [op_c3 hn408 hn409 hy410]
                  show (node p2172 p2172) = (node p2172 p2172)
                  rfl
                · have hn411 : ¬ c4 (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) := by
                    intro h
                    obtain ⟨p2693, p2694, p2695, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn412 : ¬ c5 (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) := by
                    intro h
                    obtain ⟨p2696, p2697, p2698, p2699, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn400 hn401 hm402 hn411 hn412]
                  show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
                  have hn413 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)) := by
                    intro h
                    obtain ⟨p2700, p2701, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn414 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)) := by
                    intro h
                    obtain ⟨p2702, p2703, p2704, p2705, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn415 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)) := by
                    intro h
                    obtain ⟨p2706, p2707, p2708, p2709, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn416 : ¬ c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)) := by
                    intro h
                    obtain ⟨p2710, p2711, p2712, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn417 : ¬ c5 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171)) := by
                    intro h
                    obtain ⟨p2713, p2714, p2715, p2716, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn413 hn414 hn415 hn416 hn417]
                  show v0 = (op (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))))
                  have hn418 : ¬ c1 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))) := by
                    intro h
                    obtain ⟨p2717, p2718, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn419 : ¬ c2 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))) := by
                    intro h
                    obtain ⟨p2719, p2720, p2721, p2722, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn420 : ¬ c3 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))) := by
                    intro h
                    obtain ⟨p2723, p2724, p2725, p2726, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy421 : c4 (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node (node (node v2 p2173) (node v0 v0)) (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171))) := c4_intro (node (node (node (node p2170 (node p2171 p2171)) (node p2172 p2172)) (node p2173 p2173)) p2171) (node v2 p2173) v0
                  rw [op_c4 hn418 hn419 hn420 hy421]
                  show v0 = v0
                  rfl
      · by_cases hm422 : c4 v1 v3
        · obtain ⟨p2730, p2731, p2732, ea422, eb422⟩ := c4_elim hm422
          have e422_0 : (node v1 (node (node p2731 (node p2732 p2732)) v1)) = v3 := by grind
          subst e422_0
          have e422_1 : v1 = p2730 := by grind
          subst e422_1
          rw [op_c4 hm1 hm127 hm288 hm422]
          show v0 = (op v1 (op v1 (op (op (op v2 p2732) (op v0 v0)) v1)))
          by_cases hm423 : c1 v2 p2732
          · obtain ⟨p2746, p2747, ea423, eb423⟩ := c1_elim hm423
            have e423_0 : (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) = v2 := by grind
            subst e423_0
            have e423_1 : (node (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747) = p2732 := by grind
            subst e423_1
            rw [op_c1 hm423]
            show v0 = (op v1 (op v1 (op (op (node p2746 (node p2747 p2747)) (op v0 v0)) v1)))
            have hn424 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p2760, p2761, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn425 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p2762, p2763, p2764, p2765, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn426 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p2766, p2767, p2768, p2769, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn427 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p2770, p2771, p2772, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn428 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p2773, p2774, p2775, p2776, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn424 hn425 hn426 hn427 hn428]
            show v0 = (op v1 (op v1 (op (op (node p2746 (node p2747 p2747)) (node v0 v0)) v1)))
            have hn429 : ¬ c1 (node p2746 (node p2747 p2747)) (node v0 v0) := by
              intro h
              obtain ⟨p2777, p2778, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn430 : ¬ c2 (node p2746 (node p2747 p2747)) (node v0 v0) := by
              intro h
              obtain ⟨p2779, p2780, p2781, p2782, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn431 : ¬ c3 (node p2746 (node p2747 p2747)) (node v0 v0) := by
              intro h
              obtain ⟨p2783, p2784, p2785, p2786, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn432 : ¬ c4 (node p2746 (node p2747 p2747)) (node v0 v0) := by
              intro h
              obtain ⟨p2787, p2788, p2789, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn433 : ¬ c5 (node p2746 (node p2747 p2747)) (node v0 v0) := by
              intro h
              obtain ⟨p2790, p2791, p2792, p2793, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn429 hn430 hn431 hn432 hn433]
            show v0 = (op v1 (op v1 (op (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)))
            by_cases hm434 : c1 (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1
            · obtain ⟨p2794, p2795, ea434, eb434⟩ := c1_elim hm434
              have e434_0 : (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
              subst e434_0
              have e434_1 : (node p2794 (node (node v0 v0) (node v0 v0))) = p2746 := by grind
              subst e434_1
              have e434_2 : (node p2794 (node (node v0 v0) (node v0 v0))) = p2747 := by grind
              subst e434_2
              have e434_3 : (node v0 v0) = p2795 := by grind
              subst e434_3
              rw [op_c1 hm434]
              show v0 = (op (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0)))))
              have hn435 : ¬ c1 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p2808, p2809, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn436 : ¬ c2 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p2810, p2811, p2812, p2813, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn437 : ¬ c3 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p2814, p2815, p2816, p2817, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn438 : ¬ c4 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p2818, p2819, p2820, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn439 : ¬ c5 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p2821, p2822, p2823, p2824, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn435 hn436 hn437 hn438 hn439]
              show v0 = (op (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0)))))
              have hn440 : ¬ c1 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0)))) := by
                intro h
                obtain ⟨p2825, p2826, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn441 : ¬ c2 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0)))) := by
                intro h
                obtain ⟨p2827, p2828, p2829, p2830, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy442 : c3 (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2794 (node (node v0 v0) (node v0 v0))) (node (node p2794 (node (node v0 v0) (node v0 v0))) (node p2794 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2794 (node (node v0 v0) (node v0 v0)))) := c3_intro p2794 (node v0 v0) (node p2794 (node (node v0 v0) (node v0 v0))) v0
              rw [op_c3 hn440 hn441 hy442]
              show v0 = v0
              rfl
            · by_cases hm443 : c2 (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1
              · obtain ⟨p2835, p2836, p2837, p2838, ea443, eb443⟩ := c2_elim hm443
                have e443_0 : (node p2746 (node p2747 p2747)) = v0 := by grind
                subst e443_0
                have e443_1 : (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) = v1 := by grind
                subst e443_1
                have e443_2 : p2746 = p2835 := by grind
                subst e443_2
                have e443_3 : p2747 = p2836 := by grind
                subst e443_3
                have e443_4 : p2746 = p2837 := by grind
                subst e443_4
                have e443_5 : p2747 = p2838 := by grind
                subst e443_5
                rw [op_c2 hm434 hm443]
                show (node p2746 (node p2747 p2747)) = (op (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) (op (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747))
                have hn444 : ¬ c1 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747 := by
                  intro h
                  obtain ⟨p2855, p2856, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn445 : ¬ c2 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747 := by
                  intro h
                  obtain ⟨p2857, p2858, p2859, p2860, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn446 : ¬ c3 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747 := by
                  intro h
                  obtain ⟨p2861, p2862, p2863, p2864, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn447 : ¬ c4 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747 := by
                  intro h
                  obtain ⟨p2865, p2866, p2867, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn448 : ¬ c5 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747 := by
                  intro h
                  obtain ⟨p2868, p2869, p2870, p2871, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn444 hn445 hn446 hn447 hn448]
                show (node p2746 (node p2747 p2747)) = (op (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) (node (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747))
                have hy449 : c1 (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) (node (node (node (node p2746 (node p2747 p2747)) (node (node p2746 (node p2747 p2747)) (node p2746 (node p2747 p2747)))) p2747) p2747) := c1_intro p2746 p2747
                rw [op_c1 hy449]
                show (node p2746 (node p2747 p2747)) = (node p2746 (node p2747 p2747))
                rfl
              · by_cases hm450 : c3 (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1
                · obtain ⟨p2874, p2875, p2876, p2877, ea450, eb450⟩ := c3_elim hm450
                  have e450_0 : (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) = v1 := by grind
                  subst e450_0
                  have e450_1 : (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) = p2746 := by grind
                  subst e450_1
                  have e450_2 : (node v0 v0) = p2875 := by grind
                  subst e450_2
                  have e450_3 : p2747 = p2877 := by grind
                  subst e450_3
                  rw [op_c3 hm434 hm443 hm450]
                  show v0 = (op (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) (op (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747))
                  have hn451 : ¬ c1 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747 := by
                    intro h
                    obtain ⟨p2898, p2899, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn452 : ¬ c2 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747 := by
                    intro h
                    obtain ⟨p2900, p2901, p2902, p2903, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn453 : ¬ c3 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747 := by
                    intro h
                    obtain ⟨p2904, p2905, p2906, p2907, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn454 : ¬ c4 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747 := by
                    intro h
                    obtain ⟨p2908, p2909, p2910, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn455 : ¬ c5 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747 := by
                    intro h
                    obtain ⟨p2911, p2912, p2913, p2914, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn451 hn452 hn453 hn454 hn455]
                  show v0 = (op (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) (node (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747))
                  have hn456 : ¬ c1 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) (node (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747) := by
                    intro h
                    obtain ⟨p2915, p2916, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn457 : ¬ c2 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) (node (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747) := by
                    intro h
                    obtain ⟨p2917, p2918, p2919, p2920, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy458 : c3 (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) (node (node (node (node (node (node p2874 (node (node v0 v0) (node v0 v0))) (node p2876 p2876)) (node p2747 p2747)) (node v0 v0)) p2876) p2747) := c3_intro (node p2874 (node (node v0 v0) (node v0 v0))) p2876 p2747 v0
                  rw [op_c3 hn456 hn457 hy458]
                  show v0 = v0
                  rfl
                · by_cases hm459 : c4 (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1
                  · obtain ⟨p2925, p2926, p2927, ea459, eb459⟩ := c4_elim hm459
                    have e459_0 : (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) = v1 := by grind
                    subst e459_0
                    have e459_1 : (node (node p2746 (node p2747 p2747)) (node v0 v0)) = p2925 := by grind
                    subst e459_1
                    rw [op_c4 hm434 hm443 hm450 hm459]
                    show v0 = (op (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) (op (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927))
                    have hn460 : ¬ c1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927 := by
                      intro h
                      obtain ⟨p2951, p2952, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn461 : ¬ c2 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927 := by
                      intro h
                      obtain ⟨p2953, p2954, p2955, p2956, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn462 : ¬ c3 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927 := by
                      intro h
                      obtain ⟨p2957, p2958, p2959, p2960, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn463 : ¬ c4 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927 := by
                      intro h
                      obtain ⟨p2961, p2962, p2963, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn464 : ¬ c5 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927 := by
                      intro h
                      obtain ⟨p2964, p2965, p2966, p2967, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn460 hn461 hn462 hn463 hn464]
                    show v0 = (op (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) (node (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927))
                    have hn465 : ¬ c1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) (node (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927) := by
                      intro h
                      obtain ⟨p2968, p2969, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy466 : c2 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) (node (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node (node p2926 (node p2927 p2927)) (node (node p2746 (node p2747 p2747)) (node v0 v0)))) p2927) := c2_intro (node p2746 (node p2747 p2747)) v0 p2926 p2927
                    rw [op_c2 hn465 hy466]
                    show v0 = v0
                    rfl
                  · have hn467 : ¬ c5 (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1 := by
                      intro h
                      obtain ⟨p2974, p2975, p2976, p2977, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      have w := c4_intro (node (node p2746 (node p2747 p2747)) (node v0 v0)) (node p2975 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) p2976)) p2977
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hm434 hm443 hm450 hm459 hn467]
                    show v0 = (op v1 (op v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)))
                    have hn468 : ¬ c1 v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1) := by
                      intro h
                      obtain ⟨p3001, p3002, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn469 : ¬ c2 v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1) := by
                      intro h
                      obtain ⟨p3003, p3004, p3005, p3006, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn470 : ¬ c3 v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1) := by
                      intro h
                      obtain ⟨p3007, p3008, p3009, p3010, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn471 : ¬ c4 v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1) := by
                      intro h
                      obtain ⟨p3011, p3012, p3013, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn472 : ¬ c5 v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1) := by
                      intro h
                      obtain ⟨p3014, p3015, p3016, p3017, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn468 hn469 hn470 hn471 hn472]
                    show v0 = (op v1 (node v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)))
                    have hn473 : ¬ c1 v1 (node v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)) := by
                      intro h
                      obtain ⟨p3018, p3019, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn474 : ¬ c2 v1 (node v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)) := by
                      intro h
                      obtain ⟨p3020, p3021, p3022, p3023, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn475 : ¬ c3 v1 (node v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)) := by
                      intro h
                      obtain ⟨p3024, p3025, p3026, p3027, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy476 : c4 v1 (node v1 (node (node (node p2746 (node p2747 p2747)) (node v0 v0)) v1)) := c4_intro v1 (node p2746 (node p2747 p2747)) v0
                    rw [op_c4 hn473 hn474 hn475 hy476]
                    show v0 = v0
                    rfl
          · by_cases hm477 : c2 v2 p2732
            · obtain ⟨p3031, p3032, p3033, p3034, ea477, eb477⟩ := c2_elim hm477
              have e477_0 : (node (node p3031 (node p3032 p3032)) (node (node p3033 (node p3034 p3034)) (node p3031 (node p3032 p3032)))) = v2 := by grind
              subst e477_0
              have e477_1 : (node (node (node p3031 (node p3032 p3032)) (node (node p3033 (node p3034 p3034)) (node p3031 (node p3032 p3032)))) p3034) = p2732 := by grind
              subst e477_1
              rw [op_c2 hm423 hm477]
              show v0 = (op v1 (op v1 (op (op p3032 (op v0 v0)) v1)))
              have hn478 : ¬ c1 v0 v0 := by
                intro h
                obtain ⟨p3051, p3052, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn479 : ¬ c2 v0 v0 := by
                intro h
                obtain ⟨p3053, p3054, p3055, p3056, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn480 : ¬ c3 v0 v0 := by
                intro h
                obtain ⟨p3057, p3058, p3059, p3060, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn481 : ¬ c4 v0 v0 := by
                intro h
                obtain ⟨p3061, p3062, p3063, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn482 : ¬ c5 v0 v0 := by
                intro h
                obtain ⟨p3064, p3065, p3066, p3067, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn478 hn479 hn480 hn481 hn482]
              show v0 = (op v1 (op v1 (op (op p3032 (node v0 v0)) v1)))
              have hn483 : ¬ c1 p3032 (node v0 v0) := by
                intro h
                obtain ⟨p3068, p3069, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn484 : ¬ c2 p3032 (node v0 v0) := by
                intro h
                obtain ⟨p3070, p3071, p3072, p3073, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn485 : ¬ c3 p3032 (node v0 v0) := by
                intro h
                obtain ⟨p3074, p3075, p3076, p3077, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn486 : ¬ c4 p3032 (node v0 v0) := by
                intro h
                obtain ⟨p3078, p3079, p3080, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn487 : ¬ c5 p3032 (node v0 v0) := by
                intro h
                obtain ⟨p3081, p3082, p3083, p3084, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn483 hn484 hn485 hn486 hn487]
              show v0 = (op v1 (op v1 (op (node p3032 (node v0 v0)) v1)))
              by_cases hm488 : c1 (node p3032 (node v0 v0)) v1
              · obtain ⟨p3085, p3086, ea488, eb488⟩ := c1_elim hm488
                have e488_0 : (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                subst e488_0
                have e488_1 : (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) = p3032 := by grind
                subst e488_1
                have e488_2 : (node v0 v0) = p3086 := by grind
                subst e488_2
                rw [op_c1 hm488]
                show v0 = (op (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0)))))
                have hn489 : ¬ c1 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p3101, p3102, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn490 : ¬ c2 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p3103, p3104, p3105, p3106, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn491 : ¬ c3 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p3107, p3108, p3109, p3110, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn492 : ¬ c4 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p3111, p3112, p3113, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn493 : ¬ c5 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p3114, p3115, p3116, p3117, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn489 hn490 hn491 hn492 hn493]
                show v0 = (op (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0)))))
                have hn494 : ¬ c1 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0)))) := by
                  intro h
                  obtain ⟨p3118, p3119, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn495 : ¬ c2 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0)))) := by
                  intro h
                  obtain ⟨p3120, p3121, p3122, p3123, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy496 : c3 (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3085 (node (node v0 v0) (node v0 v0))) (node (node p3085 (node (node v0 v0) (node v0 v0))) (node p3085 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3085 (node (node v0 v0) (node v0 v0)))) := c3_intro p3085 (node v0 v0) (node p3085 (node (node v0 v0) (node v0 v0))) v0
                rw [op_c3 hn494 hn495 hy496]
                show v0 = v0
                rfl
              · by_cases hm497 : c2 (node p3032 (node v0 v0)) v1
                · obtain ⟨p3128, p3129, p3130, p3131, ea497, eb497⟩ := c2_elim hm497
                  have e497_0 : (node p3128 (node p3129 p3129)) = v0 := by grind
                  subst e497_0
                  have e497_1 : (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) = v1 := by grind
                  subst e497_1
                  have e497_2 : (node p3128 (node p3129 p3129)) = p3032 := by grind
                  subst e497_2
                  have e497_3 : p3128 = p3130 := by grind
                  subst e497_3
                  have e497_4 : p3129 = p3131 := by grind
                  subst e497_4
                  rw [op_c2 hm488 hm497]
                  show (node p3128 (node p3129 p3129)) = (op (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) (op (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129))
                  have hn498 : ¬ c1 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129 := by
                    intro h
                    obtain ⟨p3150, p3151, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn499 : ¬ c2 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129 := by
                    intro h
                    obtain ⟨p3152, p3153, p3154, p3155, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn500 : ¬ c3 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129 := by
                    intro h
                    obtain ⟨p3156, p3157, p3158, p3159, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn501 : ¬ c4 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129 := by
                    intro h
                    obtain ⟨p3160, p3161, p3162, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn502 : ¬ c5 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129 := by
                    intro h
                    obtain ⟨p3163, p3164, p3165, p3166, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn498 hn499 hn500 hn501 hn502]
                  show (node p3128 (node p3129 p3129)) = (op (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) (node (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129))
                  have hy503 : c1 (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) (node (node (node (node p3128 (node p3129 p3129)) (node (node p3128 (node p3129 p3129)) (node p3128 (node p3129 p3129)))) p3129) p3129) := c1_intro p3128 p3129
                  rw [op_c1 hy503]
                  show (node p3128 (node p3129 p3129)) = (node p3128 (node p3129 p3129))
                  rfl
                · by_cases hm504 : c3 (node p3032 (node v0 v0)) v1
                  · obtain ⟨p3169, p3170, p3171, p3172, ea504, eb504⟩ := c3_elim hm504
                    have e504_0 : (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) = v1 := by grind
                    subst e504_0
                    have e504_1 : (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) = p3032 := by grind
                    subst e504_1
                    have e504_2 : (node v0 v0) = p3170 := by grind
                    subst e504_2
                    rw [op_c3 hm488 hm497 hm504]
                    show v0 = (op (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) (op (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172))
                    have hn505 : ¬ c1 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172 := by
                      intro h
                      obtain ⟨p3195, p3196, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn506 : ¬ c2 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172 := by
                      intro h
                      obtain ⟨p3197, p3198, p3199, p3200, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn507 : ¬ c3 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172 := by
                      intro h
                      obtain ⟨p3201, p3202, p3203, p3204, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn508 : ¬ c4 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172 := by
                      intro h
                      obtain ⟨p3205, p3206, p3207, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn509 : ¬ c5 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172 := by
                      intro h
                      obtain ⟨p3208, p3209, p3210, p3211, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn505 hn506 hn507 hn508 hn509]
                    show v0 = (op (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) (node (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172))
                    have hn510 : ¬ c1 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) (node (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172) := by
                      intro h
                      obtain ⟨p3212, p3213, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn511 : ¬ c2 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) (node (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172) := by
                      intro h
                      obtain ⟨p3214, p3215, p3216, p3217, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy512 : c3 (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) (node (node (node (node (node (node p3169 (node (node v0 v0) (node v0 v0))) (node p3171 p3171)) (node p3172 p3172)) (node v0 v0)) p3171) p3172) := c3_intro (node p3169 (node (node v0 v0) (node v0 v0))) p3171 p3172 v0
                    rw [op_c3 hn510 hn511 hy512]
                    show v0 = v0
                    rfl
                  · by_cases hm513 : c4 (node p3032 (node v0 v0)) v1
                    · obtain ⟨p3222, p3223, p3224, ea513, eb513⟩ := c4_elim hm513
                      have e513_0 : (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) = v1 := by grind
                      subst e513_0
                      have e513_1 : (node p3032 (node v0 v0)) = p3222 := by grind
                      subst e513_1
                      rw [op_c4 hm488 hm497 hm504 hm513]
                      show v0 = (op (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) (op (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224))
                      have hn514 : ¬ c1 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224 := by
                        intro h
                        obtain ⟨p3250, p3251, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn515 : ¬ c2 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224 := by
                        intro h
                        obtain ⟨p3252, p3253, p3254, p3255, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn516 : ¬ c3 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224 := by
                        intro h
                        obtain ⟨p3256, p3257, p3258, p3259, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn517 : ¬ c4 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224 := by
                        intro h
                        obtain ⟨p3260, p3261, p3262, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn518 : ¬ c5 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224 := by
                        intro h
                        obtain ⟨p3263, p3264, p3265, p3266, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn514 hn515 hn516 hn517 hn518]
                      show v0 = (op (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) (node (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224))
                      have hn519 : ¬ c1 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) (node (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224) := by
                        intro h
                        obtain ⟨p3267, p3268, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy520 : c2 (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) (node (node (node p3032 (node v0 v0)) (node (node p3223 (node p3224 p3224)) (node p3032 (node v0 v0)))) p3224) := c2_intro p3032 v0 p3223 p3224
                      rw [op_c2 hn519 hy520]
                      show v0 = v0
                      rfl
                    · have hn521 : ¬ c5 (node p3032 (node v0 v0)) v1 := by
                        intro h
                        obtain ⟨p3273, p3274, p3275, p3276, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        have w := c4_intro (node p3032 (node v0 v0)) (node p3274 (node (node p3032 (node v0 v0)) p3275)) p3276
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hm488 hm497 hm504 hm513 hn521]
                      show v0 = (op v1 (op v1 (node (node p3032 (node v0 v0)) v1)))
                      have hn522 : ¬ c1 v1 (node (node p3032 (node v0 v0)) v1) := by
                        intro h
                        obtain ⟨p3302, p3303, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn523 : ¬ c2 v1 (node (node p3032 (node v0 v0)) v1) := by
                        intro h
                        obtain ⟨p3304, p3305, p3306, p3307, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn524 : ¬ c3 v1 (node (node p3032 (node v0 v0)) v1) := by
                        intro h
                        obtain ⟨p3308, p3309, p3310, p3311, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn525 : ¬ c4 v1 (node (node p3032 (node v0 v0)) v1) := by
                        intro h
                        obtain ⟨p3312, p3313, p3314, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn526 : ¬ c5 v1 (node (node p3032 (node v0 v0)) v1) := by
                        intro h
                        obtain ⟨p3315, p3316, p3317, p3318, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn522 hn523 hn524 hn525 hn526]
                      show v0 = (op v1 (node v1 (node (node p3032 (node v0 v0)) v1)))
                      have hn527 : ¬ c1 v1 (node v1 (node (node p3032 (node v0 v0)) v1)) := by
                        intro h
                        obtain ⟨p3319, p3320, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn528 : ¬ c2 v1 (node v1 (node (node p3032 (node v0 v0)) v1)) := by
                        intro h
                        obtain ⟨p3321, p3322, p3323, p3324, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn529 : ¬ c3 v1 (node v1 (node (node p3032 (node v0 v0)) v1)) := by
                        intro h
                        obtain ⟨p3325, p3326, p3327, p3328, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy530 : c4 v1 (node v1 (node (node p3032 (node v0 v0)) v1)) := c4_intro v1 p3032 v0
                      rw [op_c4 hn527 hn528 hn529 hy530]
                      show v0 = v0
                      rfl
            · by_cases hm531 : c3 v2 p2732
              · obtain ⟨p3332, p3333, p3334, p3335, ea531, eb531⟩ := c3_elim hm531
                have e531_0 : (node (node (node (node p3332 (node p3333 p3333)) (node p3334 p3334)) (node p3335 p3335)) p3333) = v2 := by grind
                subst e531_0
                have e531_1 : (node (node (node (node (node p3332 (node p3333 p3333)) (node p3334 p3334)) (node p3335 p3335)) p3333) p3334) = p2732 := by grind
                subst e531_1
                rw [op_c3 hm423 hm477 hm531]
                show v0 = (op v1 (op v1 (op (op p3335 (op v0 v0)) v1)))
                have hn532 : ¬ c1 v0 v0 := by
                  intro h
                  obtain ⟨p3356, p3357, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn533 : ¬ c2 v0 v0 := by
                  intro h
                  obtain ⟨p3358, p3359, p3360, p3361, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn534 : ¬ c3 v0 v0 := by
                  intro h
                  obtain ⟨p3362, p3363, p3364, p3365, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn535 : ¬ c4 v0 v0 := by
                  intro h
                  obtain ⟨p3366, p3367, p3368, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn536 : ¬ c5 v0 v0 := by
                  intro h
                  obtain ⟨p3369, p3370, p3371, p3372, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn532 hn533 hn534 hn535 hn536]
                show v0 = (op v1 (op v1 (op (op p3335 (node v0 v0)) v1)))
                have hn537 : ¬ c1 p3335 (node v0 v0) := by
                  intro h
                  obtain ⟨p3373, p3374, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn538 : ¬ c2 p3335 (node v0 v0) := by
                  intro h
                  obtain ⟨p3375, p3376, p3377, p3378, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn539 : ¬ c3 p3335 (node v0 v0) := by
                  intro h
                  obtain ⟨p3379, p3380, p3381, p3382, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn540 : ¬ c4 p3335 (node v0 v0) := by
                  intro h
                  obtain ⟨p3383, p3384, p3385, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn541 : ¬ c5 p3335 (node v0 v0) := by
                  intro h
                  obtain ⟨p3386, p3387, p3388, p3389, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn537 hn538 hn539 hn540 hn541]
                show v0 = (op v1 (op v1 (op (node p3335 (node v0 v0)) v1)))
                by_cases hm542 : c1 (node p3335 (node v0 v0)) v1
                · obtain ⟨p3390, p3391, ea542, eb542⟩ := c1_elim hm542
                  have e542_0 : (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                  subst e542_0
                  have e542_1 : (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) = p3335 := by grind
                  subst e542_1
                  have e542_2 : (node v0 v0) = p3391 := by grind
                  subst e542_2
                  rw [op_c1 hm542]
                  show v0 = (op (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0)))))
                  have hn543 : ¬ c1 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p3410, p3411, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn544 : ¬ c2 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p3412, p3413, p3414, p3415, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn545 : ¬ c3 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p3416, p3417, p3418, p3419, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn546 : ¬ c4 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p3420, p3421, p3422, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn547 : ¬ c5 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p3423, p3424, p3425, p3426, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn543 hn544 hn545 hn546 hn547]
                  show v0 = (op (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0)))))
                  have hn548 : ¬ c1 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p3427, p3428, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn549 : ¬ c2 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p3429, p3430, p3431, p3432, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy550 : c3 (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3390 (node (node v0 v0) (node v0 v0))) (node (node p3390 (node (node v0 v0) (node v0 v0))) (node p3390 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3390 (node (node v0 v0) (node v0 v0)))) := c3_intro p3390 (node v0 v0) (node p3390 (node (node v0 v0) (node v0 v0))) v0
                  rw [op_c3 hn548 hn549 hy550]
                  show v0 = v0
                  rfl
                · by_cases hm551 : c2 (node p3335 (node v0 v0)) v1
                  · obtain ⟨p3437, p3438, p3439, p3440, ea551, eb551⟩ := c2_elim hm551
                    have e551_0 : (node p3437 (node p3438 p3438)) = v0 := by grind
                    subst e551_0
                    have e551_1 : (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) = v1 := by grind
                    subst e551_1
                    have e551_2 : (node p3437 (node p3438 p3438)) = p3335 := by grind
                    subst e551_2
                    have e551_3 : p3437 = p3439 := by grind
                    subst e551_3
                    have e551_4 : p3438 = p3440 := by grind
                    subst e551_4
                    rw [op_c2 hm542 hm551]
                    show (node p3437 (node p3438 p3438)) = (op (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) (op (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438))
                    have hn552 : ¬ c1 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438 := by
                      intro h
                      obtain ⟨p3463, p3464, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn553 : ¬ c2 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438 := by
                      intro h
                      obtain ⟨p3465, p3466, p3467, p3468, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn554 : ¬ c3 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438 := by
                      intro h
                      obtain ⟨p3469, p3470, p3471, p3472, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn555 : ¬ c4 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438 := by
                      intro h
                      obtain ⟨p3473, p3474, p3475, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn556 : ¬ c5 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438 := by
                      intro h
                      obtain ⟨p3476, p3477, p3478, p3479, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn552 hn553 hn554 hn555 hn556]
                    show (node p3437 (node p3438 p3438)) = (op (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) (node (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438))
                    have hy557 : c1 (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) (node (node (node (node p3437 (node p3438 p3438)) (node (node p3437 (node p3438 p3438)) (node p3437 (node p3438 p3438)))) p3438) p3438) := c1_intro p3437 p3438
                    rw [op_c1 hy557]
                    show (node p3437 (node p3438 p3438)) = (node p3437 (node p3438 p3438))
                    rfl
                  · by_cases hm558 : c3 (node p3335 (node v0 v0)) v1
                    · obtain ⟨p3482, p3483, p3484, p3485, ea558, eb558⟩ := c3_elim hm558
                      have e558_0 : (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) = v1 := by grind
                      subst e558_0
                      have e558_1 : (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) = p3335 := by grind
                      subst e558_1
                      have e558_2 : (node v0 v0) = p3483 := by grind
                      subst e558_2
                      rw [op_c3 hm542 hm551 hm558]
                      show v0 = (op (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) (op (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485))
                      have hn559 : ¬ c1 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485 := by
                        intro h
                        obtain ⟨p3512, p3513, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn560 : ¬ c2 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485 := by
                        intro h
                        obtain ⟨p3514, p3515, p3516, p3517, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn561 : ¬ c3 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485 := by
                        intro h
                        obtain ⟨p3518, p3519, p3520, p3521, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn562 : ¬ c4 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485 := by
                        intro h
                        obtain ⟨p3522, p3523, p3524, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn563 : ¬ c5 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485 := by
                        intro h
                        obtain ⟨p3525, p3526, p3527, p3528, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn559 hn560 hn561 hn562 hn563]
                      show v0 = (op (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) (node (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485))
                      have hn564 : ¬ c1 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) (node (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485) := by
                        intro h
                        obtain ⟨p3529, p3530, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn565 : ¬ c2 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) (node (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485) := by
                        intro h
                        obtain ⟨p3531, p3532, p3533, p3534, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy566 : c3 (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) (node (node (node (node (node (node p3482 (node (node v0 v0) (node v0 v0))) (node p3484 p3484)) (node p3485 p3485)) (node v0 v0)) p3484) p3485) := c3_intro (node p3482 (node (node v0 v0) (node v0 v0))) p3484 p3485 v0
                      rw [op_c3 hn564 hn565 hy566]
                      show v0 = v0
                      rfl
                    · by_cases hm567 : c4 (node p3335 (node v0 v0)) v1
                      · obtain ⟨p3539, p3540, p3541, ea567, eb567⟩ := c4_elim hm567
                        have e567_0 : (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) = v1 := by grind
                        subst e567_0
                        have e567_1 : (node p3335 (node v0 v0)) = p3539 := by grind
                        subst e567_1
                        rw [op_c4 hm542 hm551 hm558 hm567]
                        show v0 = (op (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) (op (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541))
                        have hn568 : ¬ c1 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541 := by
                          intro h
                          obtain ⟨p3571, p3572, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn569 : ¬ c2 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541 := by
                          intro h
                          obtain ⟨p3573, p3574, p3575, p3576, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn570 : ¬ c3 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541 := by
                          intro h
                          obtain ⟨p3577, p3578, p3579, p3580, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn571 : ¬ c4 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541 := by
                          intro h
                          obtain ⟨p3581, p3582, p3583, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn572 : ¬ c5 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541 := by
                          intro h
                          obtain ⟨p3584, p3585, p3586, p3587, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn568 hn569 hn570 hn571 hn572]
                        show v0 = (op (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) (node (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541))
                        have hn573 : ¬ c1 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) (node (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541) := by
                          intro h
                          obtain ⟨p3588, p3589, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy574 : c2 (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) (node (node (node p3335 (node v0 v0)) (node (node p3540 (node p3541 p3541)) (node p3335 (node v0 v0)))) p3541) := c2_intro p3335 v0 p3540 p3541
                        rw [op_c2 hn573 hy574]
                        show v0 = v0
                        rfl
                      · have hn575 : ¬ c5 (node p3335 (node v0 v0)) v1 := by
                          intro h
                          obtain ⟨p3594, p3595, p3596, p3597, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          have w := c4_intro (node p3335 (node v0 v0)) (node p3595 (node (node p3335 (node v0 v0)) p3596)) p3597
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hm542 hm551 hm558 hm567 hn575]
                        show v0 = (op v1 (op v1 (node (node p3335 (node v0 v0)) v1)))
                        have hn576 : ¬ c1 v1 (node (node p3335 (node v0 v0)) v1) := by
                          intro h
                          obtain ⟨p3627, p3628, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn577 : ¬ c2 v1 (node (node p3335 (node v0 v0)) v1) := by
                          intro h
                          obtain ⟨p3629, p3630, p3631, p3632, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn578 : ¬ c3 v1 (node (node p3335 (node v0 v0)) v1) := by
                          intro h
                          obtain ⟨p3633, p3634, p3635, p3636, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn579 : ¬ c4 v1 (node (node p3335 (node v0 v0)) v1) := by
                          intro h
                          obtain ⟨p3637, p3638, p3639, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn580 : ¬ c5 v1 (node (node p3335 (node v0 v0)) v1) := by
                          intro h
                          obtain ⟨p3640, p3641, p3642, p3643, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn576 hn577 hn578 hn579 hn580]
                        show v0 = (op v1 (node v1 (node (node p3335 (node v0 v0)) v1)))
                        have hn581 : ¬ c1 v1 (node v1 (node (node p3335 (node v0 v0)) v1)) := by
                          intro h
                          obtain ⟨p3644, p3645, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn582 : ¬ c2 v1 (node v1 (node (node p3335 (node v0 v0)) v1)) := by
                          intro h
                          obtain ⟨p3646, p3647, p3648, p3649, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn583 : ¬ c3 v1 (node v1 (node (node p3335 (node v0 v0)) v1)) := by
                          intro h
                          obtain ⟨p3650, p3651, p3652, p3653, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy584 : c4 v1 (node v1 (node (node p3335 (node v0 v0)) v1)) := c4_intro v1 p3335 v0
                        rw [op_c4 hn581 hn582 hn583 hy584]
                        show v0 = v0
                        rfl
              · by_cases hm585 : c4 v2 p2732
                · obtain ⟨p3657, p3658, p3659, ea585, eb585⟩ := c4_elim hm585
                  have e585_0 : (node v2 (node (node p3658 (node p3659 p3659)) v2)) = p2732 := by grind
                  subst e585_0
                  have e585_1 : v2 = p3657 := by grind
                  subst e585_1
                  rw [op_c4 hm423 hm477 hm531 hm585]
                  show v0 = (op v1 (op v1 (op (op p3659 (op v0 v0)) v1)))
                  have hn586 : ¬ c1 v0 v0 := by
                    intro h
                    obtain ⟨p3683, p3684, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn587 : ¬ c2 v0 v0 := by
                    intro h
                    obtain ⟨p3685, p3686, p3687, p3688, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn588 : ¬ c3 v0 v0 := by
                    intro h
                    obtain ⟨p3689, p3690, p3691, p3692, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn589 : ¬ c4 v0 v0 := by
                    intro h
                    obtain ⟨p3693, p3694, p3695, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn590 : ¬ c5 v0 v0 := by
                    intro h
                    obtain ⟨p3696, p3697, p3698, p3699, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn586 hn587 hn588 hn589 hn590]
                  show v0 = (op v1 (op v1 (op (op p3659 (node v0 v0)) v1)))
                  have hn591 : ¬ c1 p3659 (node v0 v0) := by
                    intro h
                    obtain ⟨p3700, p3701, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn592 : ¬ c2 p3659 (node v0 v0) := by
                    intro h
                    obtain ⟨p3702, p3703, p3704, p3705, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn593 : ¬ c3 p3659 (node v0 v0) := by
                    intro h
                    obtain ⟨p3706, p3707, p3708, p3709, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn594 : ¬ c4 p3659 (node v0 v0) := by
                    intro h
                    obtain ⟨p3710, p3711, p3712, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn595 : ¬ c5 p3659 (node v0 v0) := by
                    intro h
                    obtain ⟨p3713, p3714, p3715, p3716, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn591 hn592 hn593 hn594 hn595]
                  show v0 = (op v1 (op v1 (op (node p3659 (node v0 v0)) v1)))
                  by_cases hm596 : c1 (node p3659 (node v0 v0)) v1
                  · obtain ⟨p3717, p3718, ea596, eb596⟩ := c1_elim hm596
                    have e596_0 : (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                    subst e596_0
                    have e596_1 : (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) = p3659 := by grind
                    subst e596_1
                    have e596_2 : (node v0 v0) = p3718 := by grind
                    subst e596_2
                    rw [op_c1 hm596]
                    show v0 = (op (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0)))))
                    have hn597 : ¬ c1 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p3741, p3742, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn598 : ¬ c2 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p3743, p3744, p3745, p3746, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn599 : ¬ c3 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p3747, p3748, p3749, p3750, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn600 : ¬ c4 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p3751, p3752, p3753, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn601 : ¬ c5 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p3754, p3755, p3756, p3757, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn597 hn598 hn599 hn600 hn601]
                    show v0 = (op (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0)))))
                    have hn602 : ¬ c1 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p3758, p3759, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn603 : ¬ c2 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p3760, p3761, p3762, p3763, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy604 : c3 (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p3717 (node (node v0 v0) (node v0 v0))) (node (node p3717 (node (node v0 v0) (node v0 v0))) (node p3717 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p3717 (node (node v0 v0) (node v0 v0)))) := c3_intro p3717 (node v0 v0) (node p3717 (node (node v0 v0) (node v0 v0))) v0
                    rw [op_c3 hn602 hn603 hy604]
                    show v0 = v0
                    rfl
                  · by_cases hm605 : c2 (node p3659 (node v0 v0)) v1
                    · obtain ⟨p3768, p3769, p3770, p3771, ea605, eb605⟩ := c2_elim hm605
                      have e605_0 : (node p3768 (node p3769 p3769)) = v0 := by grind
                      subst e605_0
                      have e605_1 : (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) = v1 := by grind
                      subst e605_1
                      have e605_2 : (node p3768 (node p3769 p3769)) = p3659 := by grind
                      subst e605_2
                      have e605_3 : p3768 = p3770 := by grind
                      subst e605_3
                      have e605_4 : p3769 = p3771 := by grind
                      subst e605_4
                      rw [op_c2 hm596 hm605]
                      show (node p3768 (node p3769 p3769)) = (op (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) (op (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769))
                      have hn606 : ¬ c1 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769 := by
                        intro h
                        obtain ⟨p3798, p3799, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn607 : ¬ c2 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769 := by
                        intro h
                        obtain ⟨p3800, p3801, p3802, p3803, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn608 : ¬ c3 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769 := by
                        intro h
                        obtain ⟨p3804, p3805, p3806, p3807, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn609 : ¬ c4 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769 := by
                        intro h
                        obtain ⟨p3808, p3809, p3810, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn610 : ¬ c5 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769 := by
                        intro h
                        obtain ⟨p3811, p3812, p3813, p3814, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn606 hn607 hn608 hn609 hn610]
                      show (node p3768 (node p3769 p3769)) = (op (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) (node (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769))
                      have hy611 : c1 (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) (node (node (node (node p3768 (node p3769 p3769)) (node (node p3768 (node p3769 p3769)) (node p3768 (node p3769 p3769)))) p3769) p3769) := c1_intro p3768 p3769
                      rw [op_c1 hy611]
                      show (node p3768 (node p3769 p3769)) = (node p3768 (node p3769 p3769))
                      rfl
                    · by_cases hm612 : c3 (node p3659 (node v0 v0)) v1
                      · obtain ⟨p3817, p3818, p3819, p3820, ea612, eb612⟩ := c3_elim hm612
                        have e612_0 : (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) = v1 := by grind
                        subst e612_0
                        have e612_1 : (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) = p3659 := by grind
                        subst e612_1
                        have e612_2 : (node v0 v0) = p3818 := by grind
                        subst e612_2
                        rw [op_c3 hm596 hm605 hm612]
                        show v0 = (op (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) (op (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820))
                        have hn613 : ¬ c1 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820 := by
                          intro h
                          obtain ⟨p3851, p3852, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn614 : ¬ c2 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820 := by
                          intro h
                          obtain ⟨p3853, p3854, p3855, p3856, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn615 : ¬ c3 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820 := by
                          intro h
                          obtain ⟨p3857, p3858, p3859, p3860, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn616 : ¬ c4 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820 := by
                          intro h
                          obtain ⟨p3861, p3862, p3863, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn617 : ¬ c5 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820 := by
                          intro h
                          obtain ⟨p3864, p3865, p3866, p3867, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn613 hn614 hn615 hn616 hn617]
                        show v0 = (op (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) (node (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820))
                        have hn618 : ¬ c1 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) (node (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820) := by
                          intro h
                          obtain ⟨p3868, p3869, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn619 : ¬ c2 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) (node (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820) := by
                          intro h
                          obtain ⟨p3870, p3871, p3872, p3873, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy620 : c3 (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) (node (node (node (node (node (node p3817 (node (node v0 v0) (node v0 v0))) (node p3819 p3819)) (node p3820 p3820)) (node v0 v0)) p3819) p3820) := c3_intro (node p3817 (node (node v0 v0) (node v0 v0))) p3819 p3820 v0
                        rw [op_c3 hn618 hn619 hy620]
                        show v0 = v0
                        rfl
                      · by_cases hm621 : c4 (node p3659 (node v0 v0)) v1
                        · obtain ⟨p3878, p3879, p3880, ea621, eb621⟩ := c4_elim hm621
                          have e621_0 : (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) = v1 := by grind
                          subst e621_0
                          have e621_1 : (node p3659 (node v0 v0)) = p3878 := by grind
                          subst e621_1
                          rw [op_c4 hm596 hm605 hm612 hm621]
                          show v0 = (op (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) (op (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880))
                          have hn622 : ¬ c1 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880 := by
                            intro h
                            obtain ⟨p3914, p3915, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn623 : ¬ c2 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880 := by
                            intro h
                            obtain ⟨p3916, p3917, p3918, p3919, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn624 : ¬ c3 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880 := by
                            intro h
                            obtain ⟨p3920, p3921, p3922, p3923, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn625 : ¬ c4 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880 := by
                            intro h
                            obtain ⟨p3924, p3925, p3926, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn626 : ¬ c5 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880 := by
                            intro h
                            obtain ⟨p3927, p3928, p3929, p3930, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn622 hn623 hn624 hn625 hn626]
                          show v0 = (op (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) (node (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880))
                          have hn627 : ¬ c1 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) (node (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880) := by
                            intro h
                            obtain ⟨p3931, p3932, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy628 : c2 (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) (node (node (node p3659 (node v0 v0)) (node (node p3879 (node p3880 p3880)) (node p3659 (node v0 v0)))) p3880) := c2_intro p3659 v0 p3879 p3880
                          rw [op_c2 hn627 hy628]
                          show v0 = v0
                          rfl
                        · have hn629 : ¬ c5 (node p3659 (node v0 v0)) v1 := by
                            intro h
                            obtain ⟨p3937, p3938, p3939, p3940, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            have w := c4_intro (node p3659 (node v0 v0)) (node p3938 (node (node p3659 (node v0 v0)) p3939)) p3940
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hm596 hm605 hm612 hm621 hn629]
                          show v0 = (op v1 (op v1 (node (node p3659 (node v0 v0)) v1)))
                          have hn630 : ¬ c1 v1 (node (node p3659 (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p3974, p3975, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn631 : ¬ c2 v1 (node (node p3659 (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p3976, p3977, p3978, p3979, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn632 : ¬ c3 v1 (node (node p3659 (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p3980, p3981, p3982, p3983, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn633 : ¬ c4 v1 (node (node p3659 (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p3984, p3985, p3986, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn634 : ¬ c5 v1 (node (node p3659 (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p3987, p3988, p3989, p3990, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn630 hn631 hn632 hn633 hn634]
                          show v0 = (op v1 (node v1 (node (node p3659 (node v0 v0)) v1)))
                          have hn635 : ¬ c1 v1 (node v1 (node (node p3659 (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p3991, p3992, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn636 : ¬ c2 v1 (node v1 (node (node p3659 (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p3993, p3994, p3995, p3996, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn637 : ¬ c3 v1 (node v1 (node (node p3659 (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p3997, p3998, p3999, p4000, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy638 : c4 v1 (node v1 (node (node p3659 (node v0 v0)) v1)) := c4_intro v1 p3659 v0
                          rw [op_c4 hn635 hn636 hn637 hy638]
                          show v0 = v0
                          rfl
                · have hn639 : ¬ c5 v2 p2732 := by
                    intro h
                    obtain ⟨p4004, p4005, p4006, p4007, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro v2 (node p4005 (node v2 p4006)) p4007
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm423 hm477 hm531 hm585 hn639]
                  show v0 = (op v1 (op v1 (op (op (node v2 p2732) (op v0 v0)) v1)))
                  have hn640 : ¬ c1 v0 v0 := by
                    intro h
                    obtain ⟨p4031, p4032, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn641 : ¬ c2 v0 v0 := by
                    intro h
                    obtain ⟨p4033, p4034, p4035, p4036, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn642 : ¬ c3 v0 v0 := by
                    intro h
                    obtain ⟨p4037, p4038, p4039, p4040, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn643 : ¬ c4 v0 v0 := by
                    intro h
                    obtain ⟨p4041, p4042, p4043, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn644 : ¬ c5 v0 v0 := by
                    intro h
                    obtain ⟨p4044, p4045, p4046, p4047, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn640 hn641 hn642 hn643 hn644]
                  show v0 = (op v1 (op v1 (op (op (node v2 p2732) (node v0 v0)) v1)))
                  have hn645 : ¬ c1 (node v2 p2732) (node v0 v0) := by
                    intro h
                    obtain ⟨p4048, p4049, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn646 : ¬ c2 (node v2 p2732) (node v0 v0) := by
                    intro h
                    obtain ⟨p4050, p4051, p4052, p4053, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn647 : ¬ c3 (node v2 p2732) (node v0 v0) := by
                    intro h
                    obtain ⟨p4054, p4055, p4056, p4057, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn648 : ¬ c4 (node v2 p2732) (node v0 v0) := by
                    intro h
                    obtain ⟨p4058, p4059, p4060, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn649 : ¬ c5 (node v2 p2732) (node v0 v0) := by
                    intro h
                    obtain ⟨p4061, p4062, p4063, p4064, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn645 hn646 hn647 hn648 hn649]
                  show v0 = (op v1 (op v1 (op (node (node v2 p2732) (node v0 v0)) v1)))
                  by_cases hm650 : c1 (node (node v2 p2732) (node v0 v0)) v1
                  · obtain ⟨p4065, p4066, ea650, eb650⟩ := c1_elim hm650
                    have e650_0 : (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                    subst e650_0
                    have e650_1 : (node p4065 (node (node v0 v0) (node v0 v0))) = v2 := by grind
                    subst e650_1
                    have e650_2 : (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0)))) = p2732 := by grind
                    subst e650_2
                    have e650_3 : (node v0 v0) = p4066 := by grind
                    subst e650_3
                    rw [op_c1 hm650]
                    show v0 = (op (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0)))))
                    have hn651 : ¬ c1 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4092, p4093, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn652 : ¬ c2 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4094, p4095, p4096, p4097, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn653 : ¬ c3 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4098, p4099, p4100, p4101, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn654 : ¬ c4 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4102, p4103, p4104, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn655 : ¬ c5 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4105, p4106, p4107, p4108, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn651 hn652 hn653 hn654 hn655]
                    show v0 = (op (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0)))))
                    have hn656 : ¬ c1 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p4109, p4110, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn657 : ¬ c2 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p4111, p4112, p4113, p4114, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy658 : c3 (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4065 (node (node v0 v0) (node v0 v0))) (node (node p4065 (node (node v0 v0) (node v0 v0))) (node p4065 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4065 (node (node v0 v0) (node v0 v0)))) := c3_intro p4065 (node v0 v0) (node p4065 (node (node v0 v0) (node v0 v0))) v0
                    rw [op_c3 hn656 hn657 hy658]
                    show v0 = v0
                    rfl
                  · by_cases hm659 : c2 (node (node v2 p2732) (node v0 v0)) v1
                    · obtain ⟨p4119, p4120, p4121, p4122, ea659, eb659⟩ := c2_elim hm659
                      have e659_0 : (node v2 (node p4120 p4120)) = v0 := by grind
                      subst e659_0
                      have e659_1 : (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) = v1 := by grind
                      subst e659_1
                      have e659_2 : (node p4120 p4120) = p2732 := by grind
                      subst e659_2
                      have e659_3 : v2 = p4119 := by grind
                      subst e659_3
                      have e659_4 : v2 = p4121 := by grind
                      subst e659_4
                      have e659_5 : p4120 = p4122 := by grind
                      subst e659_5
                      rw [op_c2 hm650 hm659]
                      show (node v2 (node p4120 p4120)) = (op (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) (op (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120))
                      have hn660 : ¬ c1 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120 := by
                        intro h
                        obtain ⟨p4152, p4153, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn661 : ¬ c2 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120 := by
                        intro h
                        obtain ⟨p4154, p4155, p4156, p4157, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn662 : ¬ c3 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120 := by
                        intro h
                        obtain ⟨p4158, p4159, p4160, p4161, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn663 : ¬ c4 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120 := by
                        intro h
                        obtain ⟨p4162, p4163, p4164, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn664 : ¬ c5 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120 := by
                        intro h
                        obtain ⟨p4165, p4166, p4167, p4168, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn660 hn661 hn662 hn663 hn664]
                      show (node v2 (node p4120 p4120)) = (op (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) (node (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120))
                      have hy665 : c1 (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) (node (node (node (node v2 (node p4120 p4120)) (node (node v2 (node p4120 p4120)) (node v2 (node p4120 p4120)))) p4120) p4120) := c1_intro v2 p4120
                      rw [op_c1 hy665]
                      show (node v2 (node p4120 p4120)) = (node v2 (node p4120 p4120))
                      rfl
                    · by_cases hm666 : c3 (node (node v2 p2732) (node v0 v0)) v1
                      · obtain ⟨p4171, p4172, p4173, p4174, ea666, eb666⟩ := c3_elim hm666
                        have e666_0 : (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) = v1 := by grind
                        subst e666_0
                        have e666_1 : (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) = v2 := by grind
                        subst e666_1
                        have e666_2 : (node p4174 p4174) = p2732 := by grind
                        subst e666_2
                        have e666_3 : (node v0 v0) = p4172 := by grind
                        subst e666_3
                        rw [op_c3 hm650 hm659 hm666]
                        show v0 = (op (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) (op (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174))
                        have hn667 : ¬ c1 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174 := by
                          intro h
                          obtain ⟨p4208, p4209, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn668 : ¬ c2 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174 := by
                          intro h
                          obtain ⟨p4210, p4211, p4212, p4213, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn669 : ¬ c3 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174 := by
                          intro h
                          obtain ⟨p4214, p4215, p4216, p4217, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn670 : ¬ c4 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174 := by
                          intro h
                          obtain ⟨p4218, p4219, p4220, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn671 : ¬ c5 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174 := by
                          intro h
                          obtain ⟨p4221, p4222, p4223, p4224, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn667 hn668 hn669 hn670 hn671]
                        show v0 = (op (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) (node (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174))
                        have hn672 : ¬ c1 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) (node (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174) := by
                          intro h
                          obtain ⟨p4225, p4226, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn673 : ¬ c2 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) (node (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174) := by
                          intro h
                          obtain ⟨p4227, p4228, p4229, p4230, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy674 : c3 (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) (node (node (node (node (node (node p4171 (node (node v0 v0) (node v0 v0))) (node p4173 p4173)) (node p4174 p4174)) (node v0 v0)) p4173) p4174) := c3_intro (node p4171 (node (node v0 v0) (node v0 v0))) p4173 p4174 v0
                        rw [op_c3 hn672 hn673 hy674]
                        show v0 = v0
                        rfl
                      · by_cases hm675 : c4 (node (node v2 p2732) (node v0 v0)) v1
                        · obtain ⟨p4235, p4236, p4237, ea675, eb675⟩ := c4_elim hm675
                          have e675_0 : (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) = v1 := by grind
                          subst e675_0
                          have e675_1 : (node (node v2 p2732) (node v0 v0)) = p4235 := by grind
                          subst e675_1
                          rw [op_c4 hm650 hm659 hm666 hm675]
                          show v0 = (op (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) (op (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237))
                          have hn676 : ¬ c1 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237 := by
                            intro h
                            obtain ⟨p4274, p4275, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn677 : ¬ c2 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237 := by
                            intro h
                            obtain ⟨p4276, p4277, p4278, p4279, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn678 : ¬ c3 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237 := by
                            intro h
                            obtain ⟨p4280, p4281, p4282, p4283, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn679 : ¬ c4 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237 := by
                            intro h
                            obtain ⟨p4284, p4285, p4286, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn680 : ¬ c5 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237 := by
                            intro h
                            obtain ⟨p4287, p4288, p4289, p4290, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn676 hn677 hn678 hn679 hn680]
                          show v0 = (op (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) (node (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237))
                          have hn681 : ¬ c1 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) (node (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237) := by
                            intro h
                            obtain ⟨p4291, p4292, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy682 : c2 (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) (node (node (node (node v2 p2732) (node v0 v0)) (node (node p4236 (node p4237 p4237)) (node (node v2 p2732) (node v0 v0)))) p4237) := c2_intro (node v2 p2732) v0 p4236 p4237
                          rw [op_c2 hn681 hy682]
                          show v0 = v0
                          rfl
                        · have hn683 : ¬ c5 (node (node v2 p2732) (node v0 v0)) v1 := by
                            intro h
                            obtain ⟨p4297, p4298, p4299, p4300, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            have w := c4_intro (node (node v2 p2732) (node v0 v0)) (node p4298 (node (node (node v2 p2732) (node v0 v0)) p4299)) p4300
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hm650 hm659 hm666 hm675 hn683]
                          show v0 = (op v1 (op v1 (node (node (node v2 p2732) (node v0 v0)) v1)))
                          have hn684 : ¬ c1 v1 (node (node (node v2 p2732) (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p4337, p4338, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn685 : ¬ c2 v1 (node (node (node v2 p2732) (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p4339, p4340, p4341, p4342, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn686 : ¬ c3 v1 (node (node (node v2 p2732) (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p4343, p4344, p4345, p4346, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn687 : ¬ c4 v1 (node (node (node v2 p2732) (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p4347, p4348, p4349, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn688 : ¬ c5 v1 (node (node (node v2 p2732) (node v0 v0)) v1) := by
                            intro h
                            obtain ⟨p4350, p4351, p4352, p4353, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn684 hn685 hn686 hn687 hn688]
                          show v0 = (op v1 (node v1 (node (node (node v2 p2732) (node v0 v0)) v1)))
                          have hn689 : ¬ c1 v1 (node v1 (node (node (node v2 p2732) (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p4354, p4355, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn690 : ¬ c2 v1 (node v1 (node (node (node v2 p2732) (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p4356, p4357, p4358, p4359, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn691 : ¬ c3 v1 (node v1 (node (node (node v2 p2732) (node v0 v0)) v1)) := by
                            intro h
                            obtain ⟨p4360, p4361, p4362, p4363, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy692 : c4 v1 (node v1 (node (node (node v2 p2732) (node v0 v0)) v1)) := c4_intro v1 (node v2 p2732) v0
                          rw [op_c4 hn689 hn690 hn691 hy692]
                          show v0 = v0
                          rfl
        · have hn693 : ¬ c5 v1 v3 := by
            intro h
            obtain ⟨p4367, p4368, p4369, p4370, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c4_intro v1 (node p4368 (node v1 p4369)) p4370
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm1 hm127 hm288 hm422 hn693]
          show v0 = (op v1 (op v1 (op (op (op v2 (node v1 v3)) (op v0 v0)) v1)))
          by_cases hm694 : c1 v2 (node v1 v3)
          · obtain ⟨p4384, p4385, ea694, eb694⟩ := c1_elim hm694
            have e694_0 : (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) = v1 := by grind
            subst e694_0
            have e694_1 : (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) = v2 := by grind
            subst e694_1
            have e694_2 : v3 = p4385 := by grind
            subst e694_2
            rw [op_c1 hm694]
            show v0 = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (op (node p4384 (node v3 v3)) (op v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))))
            have hn695 : ¬ c1 v0 v0 := by
              intro h
              obtain ⟨p4401, p4402, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn696 : ¬ c2 v0 v0 := by
              intro h
              obtain ⟨p4403, p4404, p4405, p4406, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn697 : ¬ c3 v0 v0 := by
              intro h
              obtain ⟨p4407, p4408, p4409, p4410, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn698 : ¬ c4 v0 v0 := by
              intro h
              obtain ⟨p4411, p4412, p4413, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn699 : ¬ c5 v0 v0 := by
              intro h
              obtain ⟨p4414, p4415, p4416, p4417, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn695 hn696 hn697 hn698 hn699]
            show v0 = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (op (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))))
            have hn700 : ¬ c1 (node p4384 (node v3 v3)) (node v0 v0) := by
              intro h
              obtain ⟨p4418, p4419, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn701 : ¬ c2 (node p4384 (node v3 v3)) (node v0 v0) := by
              intro h
              obtain ⟨p4420, p4421, p4422, p4423, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn702 : ¬ c3 (node p4384 (node v3 v3)) (node v0 v0) := by
              intro h
              obtain ⟨p4424, p4425, p4426, p4427, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn703 : ¬ c4 (node p4384 (node v3 v3)) (node v0 v0) := by
              intro h
              obtain ⟨p4428, p4429, p4430, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn704 : ¬ c5 (node p4384 (node v3 v3)) (node v0 v0) := by
              intro h
              obtain ⟨p4431, p4432, p4433, p4434, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn700 hn701 hn702 hn703 hn704]
            show v0 = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))))
            have hn705 : ¬ c1 (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) := by
              intro h
              obtain ⟨p4435, p4436, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm706 : c2 (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)
            · obtain ⟨p4437, p4438, p4439, p4440, ea706, eb706⟩ := c2_elim hm706
              have e706_0 : (node p4384 (node v3 v3)) = v0 := by grind
              subst e706_0
              have e706_1 : p4384 = p4437 := by grind
              subst e706_1
              have e706_2 : v3 = p4438 := by grind
              subst e706_2
              have e706_3 : p4384 = p4439 := by grind
              subst e706_3
              have e706_4 : v3 = p4440 := by grind
              subst e706_4
              rw [op_c2 hn705 hm706]
              show (node p4384 (node v3 v3)) = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3))
              have hn707 : ¬ c1 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3 := by
                intro h
                obtain ⟨p4458, p4459, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn708 : ¬ c2 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3 := by
                intro h
                obtain ⟨p4460, p4461, p4462, p4463, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn709 : ¬ c3 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3 := by
                intro h
                obtain ⟨p4464, p4465, p4466, p4467, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn710 : ¬ c4 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3 := by
                intro h
                obtain ⟨p4468, p4469, p4470, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn711 : ¬ c5 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3 := by
                intro h
                obtain ⟨p4471, p4472, p4473, p4474, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn707 hn708 hn709 hn710 hn711]
              show (node p4384 (node v3 v3)) = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3))
              have hy712 : c1 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) v3) := c1_intro p4384 v3
              rw [op_c1 hy712]
              show (node p4384 (node v3 v3)) = (node p4384 (node v3 v3))
              rfl
            · have hn713 : ¬ c3 (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) := by
                intro h
                obtain ⟨p4477, p4478, p4479, p4480, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn714 : ¬ c4 (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) := by
                intro h
                obtain ⟨p4481, p4482, p4483, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn715 : ¬ c5 (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) := by
                intro h
                obtain ⟨p4484, p4485, p4486, p4487, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn705 hm706 hn713 hn714 hn715]
              show v0 = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))))
              have hn716 : ¬ c1 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)) := by
                intro h
                obtain ⟨p4488, p4489, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn717 : ¬ c2 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)) := by
                intro h
                obtain ⟨p4490, p4491, p4492, p4493, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn718 : ¬ c3 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)) := by
                intro h
                obtain ⟨p4494, p4495, p4496, p4497, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn719 : ¬ c4 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)) := by
                intro h
                obtain ⟨p4498, p4499, p4500, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn720 : ¬ c5 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3)) := by
                intro h
                obtain ⟨p4501, p4502, p4503, p4504, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn716 hn717 hn718 hn719 hn720]
              show v0 = (op (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))))
              have hn721 : ¬ c1 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))) := by
                intro h
                obtain ⟨p4505, p4506, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn722 : ¬ c2 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))) := by
                intro h
                obtain ⟨p4507, p4508, p4509, p4510, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn723 : ¬ c3 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))) := by
                intro h
                obtain ⟨p4511, p4512, p4513, p4514, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy724 : c4 (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node (node (node p4384 (node v3 v3)) (node v0 v0)) (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3))) := c4_intro (node (node (node p4384 (node v3 v3)) (node (node p4384 (node v3 v3)) (node p4384 (node v3 v3)))) v3) (node p4384 (node v3 v3)) v0
              rw [op_c4 hn721 hn722 hn723 hy724]
              show v0 = v0
              rfl
          · by_cases hm725 : c2 v2 (node v1 v3)
            · obtain ⟨p4518, p4519, p4520, p4521, ea725, eb725⟩ := c2_elim hm725
              have e725_0 : (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) = v1 := by grind
              subst e725_0
              have e725_1 : (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) = v2 := by grind
              subst e725_1
              have e725_2 : v3 = p4521 := by grind
              subst e725_2
              rw [op_c2 hm694 hm725]
              show v0 = (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (op p4519 (op v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))))
              have hn726 : ¬ c1 v0 v0 := by
                intro h
                obtain ⟨p4541, p4542, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn727 : ¬ c2 v0 v0 := by
                intro h
                obtain ⟨p4543, p4544, p4545, p4546, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn728 : ¬ c3 v0 v0 := by
                intro h
                obtain ⟨p4547, p4548, p4549, p4550, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn729 : ¬ c4 v0 v0 := by
                intro h
                obtain ⟨p4551, p4552, p4553, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn730 : ¬ c5 v0 v0 := by
                intro h
                obtain ⟨p4554, p4555, p4556, p4557, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn726 hn727 hn728 hn729 hn730]
              show v0 = (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (op p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))))
              have hn731 : ¬ c1 p4519 (node v0 v0) := by
                intro h
                obtain ⟨p4558, p4559, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn732 : ¬ c2 p4519 (node v0 v0) := by
                intro h
                obtain ⟨p4560, p4561, p4562, p4563, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn733 : ¬ c3 p4519 (node v0 v0) := by
                intro h
                obtain ⟨p4564, p4565, p4566, p4567, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn734 : ¬ c4 p4519 (node v0 v0) := by
                intro h
                obtain ⟨p4568, p4569, p4570, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn735 : ¬ c5 p4519 (node v0 v0) := by
                intro h
                obtain ⟨p4571, p4572, p4573, p4574, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn731 hn732 hn733 hn734 hn735]
              show v0 = (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))))
              have hn736 : ¬ c1 (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) := by
                intro h
                obtain ⟨p4575, p4576, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn737 : ¬ c2 (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) := by
                intro h
                obtain ⟨p4577, p4578, p4579, p4580, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn738 : ¬ c3 (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) := by
                intro h
                obtain ⟨p4581, p4582, p4583, p4584, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm739 : c4 (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))
              · obtain ⟨p4585, p4586, p4587, ea739, eb739⟩ := c4_elim hm739
                have e739_0 : v0 = p4518 := by grind
                subst e739_0
                have e739_1 : v0 = p4519 := by grind
                subst e739_1
                have e739_2 : (node v0 (node v0 v0)) = p4585 := by grind
                subst e739_2
                have e739_3 : p4520 = p4586 := by grind
                subst e739_3
                have e739_4 : v3 = p4587 := by grind
                subst e739_4
                rw [op_c4 hn736 hn737 hn738 hm739]
                show v0 = (op (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) (op (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3))
                have hn740 : ¬ c1 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3 := by
                  intro h
                  obtain ⟨p4606, p4607, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn741 : ¬ c2 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3 := by
                  intro h
                  obtain ⟨p4608, p4609, p4610, p4611, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn742 : ¬ c3 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3 := by
                  intro h
                  obtain ⟨p4612, p4613, p4614, p4615, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn743 : ¬ c4 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3 := by
                  intro h
                  obtain ⟨p4616, p4617, p4618, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn744 : ¬ c5 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3 := by
                  intro h
                  obtain ⟨p4619, p4620, p4621, p4622, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn740 hn741 hn742 hn743 hn744]
                show v0 = (op (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) (node (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3))
                have hn745 : ¬ c1 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) (node (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3) := by
                  intro h
                  obtain ⟨p4623, p4624, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy746 : c2 (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) (node (node (node v0 (node v0 v0)) (node (node p4520 (node v3 v3)) (node v0 (node v0 v0)))) v3) := c2_intro v0 v0 p4520 v3
                rw [op_c2 hn745 hy746]
                show v0 = v0
                rfl
              · have hn747 : ¬ c5 (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) := by
                  intro h
                  obtain ⟨p4629, p4630, p4631, p4632, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro (node v0 (node v0 v0)) (node p4630 (node (node v0 (node v0 v0)) p4631)) v3
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn736 hn737 hn738 hm739 hn747]
                show v0 = (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))))
                have hn748 : ¬ c1 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))) := by
                  intro h
                  obtain ⟨p4651, p4652, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn749 : ¬ c2 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))) := by
                  intro h
                  obtain ⟨p4653, p4654, p4655, p4656, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn750 : ¬ c3 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))) := by
                  intro h
                  obtain ⟨p4657, p4658, p4659, p4660, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn751 : ¬ c4 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))) := by
                  intro h
                  obtain ⟨p4661, p4662, p4663, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn752 : ¬ c5 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519))))) := by
                  intro h
                  obtain ⟨p4664, p4665, p4666, p4667, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn748 hn749 hn750 hn751 hn752]
                show v0 = (op (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))))
                have hn753 : ¬ c1 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))) := by
                  intro h
                  obtain ⟨p4668, p4669, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn754 : ¬ c2 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))) := by
                  intro h
                  obtain ⟨p4670, p4671, p4672, p4673, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn755 : ¬ c3 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))) := by
                  intro h
                  obtain ⟨p4674, p4675, p4676, p4677, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy756 : c4 (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) (node (node p4519 (node v0 v0)) (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))))) := c4_intro (node (node p4518 (node p4519 p4519)) (node (node p4520 (node v3 v3)) (node p4518 (node p4519 p4519)))) p4519 v0
                rw [op_c4 hn753 hn754 hn755 hy756]
                show v0 = v0
                rfl
            · by_cases hm757 : c3 v2 (node v1 v3)
              · obtain ⟨p4681, p4682, p4683, p4684, ea757, eb757⟩ := c3_elim hm757
                have e757_0 : (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) = v1 := by grind
                subst e757_0
                have e757_1 : (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) = v2 := by grind
                subst e757_1
                have e757_2 : v3 = p4683 := by grind
                subst e757_2
                rw [op_c3 hm694 hm725 hm757]
                show v0 = (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (op p4684 (op v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))))
                have hn758 : ¬ c1 v0 v0 := by
                  intro h
                  obtain ⟨p4708, p4709, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn759 : ¬ c2 v0 v0 := by
                  intro h
                  obtain ⟨p4710, p4711, p4712, p4713, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn760 : ¬ c3 v0 v0 := by
                  intro h
                  obtain ⟨p4714, p4715, p4716, p4717, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn761 : ¬ c4 v0 v0 := by
                  intro h
                  obtain ⟨p4718, p4719, p4720, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn762 : ¬ c5 v0 v0 := by
                  intro h
                  obtain ⟨p4721, p4722, p4723, p4724, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn758 hn759 hn760 hn761 hn762]
                show v0 = (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (op p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))))
                have hn763 : ¬ c1 p4684 (node v0 v0) := by
                  intro h
                  obtain ⟨p4725, p4726, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn764 : ¬ c2 p4684 (node v0 v0) := by
                  intro h
                  obtain ⟨p4727, p4728, p4729, p4730, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn765 : ¬ c3 p4684 (node v0 v0) := by
                  intro h
                  obtain ⟨p4731, p4732, p4733, p4734, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn766 : ¬ c4 p4684 (node v0 v0) := by
                  intro h
                  obtain ⟨p4735, p4736, p4737, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn767 : ¬ c5 p4684 (node v0 v0) := by
                  intro h
                  obtain ⟨p4738, p4739, p4740, p4741, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn763 hn764 hn765 hn766 hn767]
                show v0 = (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))))
                have hn768 : ¬ c1 (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) := by
                  intro h
                  obtain ⟨p4742, p4743, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn769 : ¬ c2 (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) := by
                  intro h
                  obtain ⟨p4744, p4745, p4746, p4747, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro (node p4681 (node v3 v3)) v3
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn770 : ¬ c3 (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) := by
                  intro h
                  obtain ⟨p4763, p4764, p4765, p4766, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn771 : ¬ c4 (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) := by
                  intro h
                  obtain ⟨p4767, p4768, p4769, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn772 : ¬ c5 (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) := by
                  intro h
                  obtain ⟨p4770, p4771, p4772, p4773, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn768 hn769 hn770 hn771 hn772]
                show v0 = (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))))
                have hn773 : ¬ c1 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682)) := by
                  intro h
                  obtain ⟨p4774, p4775, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn774 : ¬ c2 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682)) := by
                  intro h
                  obtain ⟨p4776, p4777, p4778, p4779, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn775 : ¬ c3 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682)) := by
                  intro h
                  obtain ⟨p4780, p4781, p4782, p4783, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn776 : ¬ c4 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682)) := by
                  intro h
                  obtain ⟨p4784, p4785, p4786, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn777 : ¬ c5 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682)) := by
                  intro h
                  obtain ⟨p4787, p4788, p4789, p4790, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn773 hn774 hn775 hn776 hn777]
                show v0 = (op (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))))
                have hn778 : ¬ c1 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))) := by
                  intro h
                  obtain ⟨p4791, p4792, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn779 : ¬ c2 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))) := by
                  intro h
                  obtain ⟨p4793, p4794, p4795, p4796, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn780 : ¬ c3 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))) := by
                  intro h
                  obtain ⟨p4797, p4798, p4799, p4800, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy781 : c4 (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) (node (node p4684 (node v0 v0)) (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682))) := c4_intro (node (node (node (node p4681 (node p4682 p4682)) (node v3 v3)) (node p4684 p4684)) p4682) p4684 v0
                rw [op_c4 hn778 hn779 hn780 hy781]
                show v0 = v0
                rfl
              · by_cases hm782 : c4 v2 (node v1 v3)
                · obtain ⟨p4804, p4805, p4806, ea782, eb782⟩ := c4_elim hm782
                  have e782_0 : v2 = v1 := by grind
                  subst e782_0
                  have e782_1 : (node (node p4805 (node p4806 p4806)) v2) = v3 := by grind
                  subst e782_1
                  have e782_2 : v2 = p4804 := by grind
                  subst e782_2
                  rw [op_c4 hm694 hm725 hm757 hm782]
                  show v0 = (op v2 (op v2 (op (op p4806 (op v0 v0)) v2)))
                  have hn783 : ¬ c1 v0 v0 := by
                    intro h
                    obtain ⟨p4833, p4834, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn784 : ¬ c2 v0 v0 := by
                    intro h
                    obtain ⟨p4835, p4836, p4837, p4838, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn785 : ¬ c3 v0 v0 := by
                    intro h
                    obtain ⟨p4839, p4840, p4841, p4842, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn786 : ¬ c4 v0 v0 := by
                    intro h
                    obtain ⟨p4843, p4844, p4845, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn787 : ¬ c5 v0 v0 := by
                    intro h
                    obtain ⟨p4846, p4847, p4848, p4849, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn783 hn784 hn785 hn786 hn787]
                  show v0 = (op v2 (op v2 (op (op p4806 (node v0 v0)) v2)))
                  have hn788 : ¬ c1 p4806 (node v0 v0) := by
                    intro h
                    obtain ⟨p4850, p4851, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn789 : ¬ c2 p4806 (node v0 v0) := by
                    intro h
                    obtain ⟨p4852, p4853, p4854, p4855, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn790 : ¬ c3 p4806 (node v0 v0) := by
                    intro h
                    obtain ⟨p4856, p4857, p4858, p4859, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn791 : ¬ c4 p4806 (node v0 v0) := by
                    intro h
                    obtain ⟨p4860, p4861, p4862, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn792 : ¬ c5 p4806 (node v0 v0) := by
                    intro h
                    obtain ⟨p4863, p4864, p4865, p4866, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn788 hn789 hn790 hn791 hn792]
                  show v0 = (op v2 (op v2 (op (node p4806 (node v0 v0)) v2)))
                  by_cases hm793 : c1 (node p4806 (node v0 v0)) v2
                  · obtain ⟨p4867, p4868, ea793, eb793⟩ := c1_elim hm793
                    have e793_0 : (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v2 := by grind
                    subst e793_0
                    have e793_1 : (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) = p4806 := by grind
                    subst e793_1
                    have e793_2 : (node v0 v0) = p4868 := by grind
                    subst e793_2
                    rw [op_c1 hm793]
                    show v0 = (op (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0)))))
                    have hn794 : ¬ c1 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4894, p4895, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn795 : ¬ c2 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4896, p4897, p4898, p4899, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn796 : ¬ c3 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4900, p4901, p4902, p4903, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn797 : ¬ c4 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4904, p4905, p4906, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn798 : ¬ c5 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0))) := by
                      intro h
                      obtain ⟨p4907, p4908, p4909, p4910, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn794 hn795 hn796 hn797 hn798]
                    show v0 = (op (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0)))))
                    have hn799 : ¬ c1 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p4911, p4912, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn800 : ¬ c2 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0)))) := by
                      intro h
                      obtain ⟨p4913, p4914, p4915, p4916, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy801 : c3 (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p4867 (node (node v0 v0) (node v0 v0))) (node (node p4867 (node (node v0 v0) (node v0 v0))) (node p4867 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p4867 (node (node v0 v0) (node v0 v0)))) := c3_intro p4867 (node v0 v0) (node p4867 (node (node v0 v0) (node v0 v0))) v0
                    rw [op_c3 hn799 hn800 hy801]
                    show v0 = v0
                    rfl
                  · by_cases hm802 : c2 (node p4806 (node v0 v0)) v2
                    · obtain ⟨p4921, p4922, p4923, p4924, ea802, eb802⟩ := c2_elim hm802
                      have e802_0 : (node p4921 (node p4922 p4922)) = v0 := by grind
                      subst e802_0
                      have e802_1 : (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) = v2 := by grind
                      subst e802_1
                      have e802_2 : (node p4921 (node p4922 p4922)) = p4806 := by grind
                      subst e802_2
                      have e802_3 : p4921 = p4923 := by grind
                      subst e802_3
                      have e802_4 : p4922 = p4924 := by grind
                      subst e802_4
                      rw [op_c2 hm793 hm802]
                      show (node p4921 (node p4922 p4922)) = (op (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) (op (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922))
                      have hn803 : ¬ c1 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922 := by
                        intro h
                        obtain ⟨p4954, p4955, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn804 : ¬ c2 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922 := by
                        intro h
                        obtain ⟨p4956, p4957, p4958, p4959, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn805 : ¬ c3 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922 := by
                        intro h
                        obtain ⟨p4960, p4961, p4962, p4963, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn806 : ¬ c4 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922 := by
                        intro h
                        obtain ⟨p4964, p4965, p4966, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn807 : ¬ c5 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922 := by
                        intro h
                        obtain ⟨p4967, p4968, p4969, p4970, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn803 hn804 hn805 hn806 hn807]
                      show (node p4921 (node p4922 p4922)) = (op (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) (node (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922))
                      have hy808 : c1 (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) (node (node (node (node p4921 (node p4922 p4922)) (node (node p4921 (node p4922 p4922)) (node p4921 (node p4922 p4922)))) p4922) p4922) := c1_intro p4921 p4922
                      rw [op_c1 hy808]
                      show (node p4921 (node p4922 p4922)) = (node p4921 (node p4922 p4922))
                      rfl
                    · by_cases hm809 : c3 (node p4806 (node v0 v0)) v2
                      · obtain ⟨p4973, p4974, p4975, p4976, ea809, eb809⟩ := c3_elim hm809
                        have e809_0 : (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) = v2 := by grind
                        subst e809_0
                        have e809_1 : (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) = p4806 := by grind
                        subst e809_1
                        have e809_2 : (node v0 v0) = p4974 := by grind
                        subst e809_2
                        rw [op_c3 hm793 hm802 hm809]
                        show v0 = (op (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) (op (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976))
                        have hn810 : ¬ c1 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976 := by
                          intro h
                          obtain ⟨p5010, p5011, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn811 : ¬ c2 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976 := by
                          intro h
                          obtain ⟨p5012, p5013, p5014, p5015, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn812 : ¬ c3 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976 := by
                          intro h
                          obtain ⟨p5016, p5017, p5018, p5019, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn813 : ¬ c4 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976 := by
                          intro h
                          obtain ⟨p5020, p5021, p5022, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn814 : ¬ c5 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976 := by
                          intro h
                          obtain ⟨p5023, p5024, p5025, p5026, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn810 hn811 hn812 hn813 hn814]
                        show v0 = (op (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) (node (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976))
                        have hn815 : ¬ c1 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) (node (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976) := by
                          intro h
                          obtain ⟨p5027, p5028, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn816 : ¬ c2 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) (node (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976) := by
                          intro h
                          obtain ⟨p5029, p5030, p5031, p5032, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy817 : c3 (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) (node (node (node (node (node (node p4973 (node (node v0 v0) (node v0 v0))) (node p4975 p4975)) (node p4976 p4976)) (node v0 v0)) p4975) p4976) := c3_intro (node p4973 (node (node v0 v0) (node v0 v0))) p4975 p4976 v0
                        rw [op_c3 hn815 hn816 hy817]
                        show v0 = v0
                        rfl
                      · by_cases hm818 : c4 (node p4806 (node v0 v0)) v2
                        · obtain ⟨p5037, p5038, p5039, ea818, eb818⟩ := c4_elim hm818
                          have e818_0 : (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) = v2 := by grind
                          subst e818_0
                          have e818_1 : (node p4806 (node v0 v0)) = p5037 := by grind
                          subst e818_1
                          rw [op_c4 hm793 hm802 hm809 hm818]
                          show v0 = (op (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) (op (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039))
                          have hn819 : ¬ c1 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039 := by
                            intro h
                            obtain ⟨p5076, p5077, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn820 : ¬ c2 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039 := by
                            intro h
                            obtain ⟨p5078, p5079, p5080, p5081, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn821 : ¬ c3 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039 := by
                            intro h
                            obtain ⟨p5082, p5083, p5084, p5085, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn822 : ¬ c4 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039 := by
                            intro h
                            obtain ⟨p5086, p5087, p5088, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn823 : ¬ c5 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039 := by
                            intro h
                            obtain ⟨p5089, p5090, p5091, p5092, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn819 hn820 hn821 hn822 hn823]
                          show v0 = (op (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) (node (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039))
                          have hn824 : ¬ c1 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) (node (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039) := by
                            intro h
                            obtain ⟨p5093, p5094, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy825 : c2 (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) (node (node (node p4806 (node v0 v0)) (node (node p5038 (node p5039 p5039)) (node p4806 (node v0 v0)))) p5039) := c2_intro p4806 v0 p5038 p5039
                          rw [op_c2 hn824 hy825]
                          show v0 = v0
                          rfl
                        · have hn826 : ¬ c5 (node p4806 (node v0 v0)) v2 := by
                            intro h
                            obtain ⟨p5099, p5100, p5101, p5102, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            have w := c4_intro (node p4806 (node v0 v0)) (node p5100 (node (node p4806 (node v0 v0)) p5101)) p5102
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hm793 hm802 hm809 hm818 hn826]
                          show v0 = (op v2 (op v2 (node (node p4806 (node v0 v0)) v2)))
                          have hn827 : ¬ c1 v2 (node (node p4806 (node v0 v0)) v2) := by
                            intro h
                            obtain ⟨p5139, p5140, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn828 : ¬ c2 v2 (node (node p4806 (node v0 v0)) v2) := by
                            intro h
                            obtain ⟨p5141, p5142, p5143, p5144, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn829 : ¬ c3 v2 (node (node p4806 (node v0 v0)) v2) := by
                            intro h
                            obtain ⟨p5145, p5146, p5147, p5148, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn830 : ¬ c4 v2 (node (node p4806 (node v0 v0)) v2) := by
                            intro h
                            obtain ⟨p5149, p5150, p5151, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn831 : ¬ c5 v2 (node (node p4806 (node v0 v0)) v2) := by
                            intro h
                            obtain ⟨p5152, p5153, p5154, p5155, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn827 hn828 hn829 hn830 hn831]
                          show v0 = (op v2 (node v2 (node (node p4806 (node v0 v0)) v2)))
                          have hn832 : ¬ c1 v2 (node v2 (node (node p4806 (node v0 v0)) v2)) := by
                            intro h
                            obtain ⟨p5156, p5157, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn833 : ¬ c2 v2 (node v2 (node (node p4806 (node v0 v0)) v2)) := by
                            intro h
                            obtain ⟨p5158, p5159, p5160, p5161, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn834 : ¬ c3 v2 (node v2 (node (node p4806 (node v0 v0)) v2)) := by
                            intro h
                            obtain ⟨p5162, p5163, p5164, p5165, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy835 : c4 v2 (node v2 (node (node p4806 (node v0 v0)) v2)) := c4_intro v2 p4806 v0
                          rw [op_c4 hn832 hn833 hn834 hy835]
                          show v0 = v0
                          rfl
                · have hn836 : ¬ c5 v2 (node v1 v3) := by
                    intro h
                    obtain ⟨p5169, p5170, p5171, p5172, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro v2 (node p5170 (node v2 p5171)) p5172
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm694 hm725 hm757 hm782 hn836]
                  show v0 = (op v1 (op v1 (op (op (node v2 (node v1 v3)) (op v0 v0)) v1)))
                  have hn837 : ¬ c1 v0 v0 := by
                    intro h
                    obtain ⟨p5199, p5200, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn838 : ¬ c2 v0 v0 := by
                    intro h
                    obtain ⟨p5201, p5202, p5203, p5204, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn839 : ¬ c3 v0 v0 := by
                    intro h
                    obtain ⟨p5205, p5206, p5207, p5208, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn840 : ¬ c4 v0 v0 := by
                    intro h
                    obtain ⟨p5209, p5210, p5211, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn841 : ¬ c5 v0 v0 := by
                    intro h
                    obtain ⟨p5212, p5213, p5214, p5215, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn837 hn838 hn839 hn840 hn841]
                  show v0 = (op v1 (op v1 (op (op (node v2 (node v1 v3)) (node v0 v0)) v1)))
                  have hn842 : ¬ c1 (node v2 (node v1 v3)) (node v0 v0) := by
                    intro h
                    obtain ⟨p5216, p5217, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn843 : ¬ c2 (node v2 (node v1 v3)) (node v0 v0) := by
                    intro h
                    obtain ⟨p5218, p5219, p5220, p5221, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn844 : ¬ c3 (node v2 (node v1 v3)) (node v0 v0) := by
                    intro h
                    obtain ⟨p5222, p5223, p5224, p5225, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn845 : ¬ c4 (node v2 (node v1 v3)) (node v0 v0) := by
                    intro h
                    obtain ⟨p5226, p5227, p5228, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn846 : ¬ c5 (node v2 (node v1 v3)) (node v0 v0) := by
                    intro h
                    obtain ⟨p5229, p5230, p5231, p5232, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn842 hn843 hn844 hn845 hn846]
                  show v0 = (op v1 (op v1 (op (node (node v2 (node v1 v3)) (node v0 v0)) v1)))
                  have hn847 : ¬ c1 (node (node v2 (node v1 v3)) (node v0 v0)) v1 := by
                    intro h
                    obtain ⟨p5233, p5234, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn848 : ¬ c2 (node (node v2 (node v1 v3)) (node v0 v0)) v1 := by
                    intro h
                    obtain ⟨p5235, p5236, p5237, p5238, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn849 : ¬ c3 (node (node v2 (node v1 v3)) (node v0 v0)) v1 := by
                    intro h
                    obtain ⟨p5239, p5240, p5241, p5242, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn850 : ¬ c4 (node (node v2 (node v1 v3)) (node v0 v0)) v1 := by
                    intro h
                    obtain ⟨p5243, p5244, p5245, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn851 : ¬ c5 (node (node v2 (node v1 v3)) (node v0 v0)) v1 := by
                    intro h
                    obtain ⟨p5246, p5247, p5248, p5249, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn847 hn848 hn849 hn850 hn851]
                  show v0 = (op v1 (op v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)))
                  have hn852 : ¬ c1 v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p5250, p5251, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn853 : ¬ c2 v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p5252, p5253, p5254, p5255, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn854 : ¬ c3 v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p5256, p5257, p5258, p5259, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn855 : ¬ c4 v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p5260, p5261, p5262, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn856 : ¬ c5 v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p5263, p5264, p5265, p5266, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn852 hn853 hn854 hn855 hn856]
                  show v0 = (op v1 (node v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)))
                  have hn857 : ¬ c1 v1 (node v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)) := by
                    intro h
                    obtain ⟨p5267, p5268, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn858 : ¬ c2 v1 (node v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)) := by
                    intro h
                    obtain ⟨p5269, p5270, p5271, p5272, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn859 : ¬ c3 v1 (node v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)) := by
                    intro h
                    obtain ⟨p5273, p5274, p5275, p5276, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy860 : c4 v1 (node v1 (node (node (node v2 (node v1 v3)) (node v0 v0)) v1)) := c4_intro v1 (node v2 (node v1 v3)) v0
                  rw [op_c4 hn857 hn858 hn859 hy860]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Afac0fa6ba6

#print axioms MDLab.TermModel.Afac0fa6ba6.law
