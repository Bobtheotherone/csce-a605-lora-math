/-!
# A term model for  x = ((y*x)*((y*y)*(x*(z*x))))*(y*y)  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A08c87946d8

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

/-- rule 1:  (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) * (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))  ->  (node X1 X1) -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (r (r a)))))) ∧ b = (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) ∧ b = (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) :=
  ⟨(l a), (l (l (l (l (r a))))), (l (r (r (r (l (l (r a))))))), (r (r (r a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) * (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3))))  ->  (node X2 X2) -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a)))))))))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (r (r (r a)))))) ∧ b = (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) ∧ b = (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) :=
  ⟨(l (l a)), (l (l (l (r a)))), (l (l (r (l (l (r a)))))), (r (r (r (l (l (r a)))))), (r (r (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) * (node X1 X1)  ->  (node (node X0 X0) (node X0 X0)) -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (l (l (r a))) (l (l (r a)))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (r a)))))) ∧ b = (node (l (l (r a))) (l (l (r a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) ∧ b = (node X1 X1) :=
  ⟨(l (l a)), (l (l (r a))), (r (r (r a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) * (node X0 X0)  ->  (node X1 X1) -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l a)) (l (l a))) (node (node (l (r (l a))) (l (r (l a)))) (r (r (r a)))))) ∧ b = (node (l (l a)) (l (l a)))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) ∧ b = (node X0 X0) :=
  ⟨(l (l a)), (l (r (l a))), (r (r (r a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) (node X0 X0) := by
  simp [c4, l, r]

/-- rule 5:  (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) * (node X0 X0)  ->  X1 -/
def c5 (a b : Tr) : Prop := a = (node (node (l (l a)) (r (l a))) (node (node (l (l a)) (l (l a))) (node (r (l a)) (node (l (r (r (r a)))) (r (l a)))))) ∧ b = (node (l (l a)) (l (l a)))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) ∧ b = (node X0 X0) :=
  ⟨(l (l a)), (r (l a)), (l (r (r (r a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) (node X0 X0) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) else if c2 a b then (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) else if c3 a b then (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) else if c4 a b then (node (l (r (l a))) (l (r (l a)))) else if c5 a b then (r (l a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (l (r (l a))) (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 v0) (op (op v1 v1) (op v0 (op v2 v0)))) (op v1 v1)) := by
  by_cases hm1 : c1 v1 v0
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = v0 := by grind
    subst e1_0
    have e1_1 : (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) = v1 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (op (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (op v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (op (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
    have hn2 : ¬ c1 (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) := by
      intro h
      obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) := by
      intro h
      obtain ⟨p1012, p1013, p1014, p1015, p1016, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) := by
      intro h
      obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c4 (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) := by
      intro h
      obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c5 (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) := by
      intro h
      obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4 hn5 hn6]
    show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (op v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
    by_cases hm7 : c1 v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
    · obtain ⟨p1026, p1027, p1028, p1029, ea7, eb7⟩ := c1_elim hm7
      have e7_0 : (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1029))) = v2 := by grind
      subst e7_0
      have e7_1 : p1000 = p1026 := by grind
      subst e7_1
      have e7_2 : p1001 = p1027 := by grind
      subst e7_2
      have e7_3 : p1002 = p1028 := by grind
      subst e7_3
      rw [op_c1 hm7]
      show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
      have hn8 : ¬ c1 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001) := by
        intro h
        obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001) := by
        intro h
        obtain ⟨p1038, p1039, p1040, p1041, p1042, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c3 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001) := by
        intro h
        obtain ⟨p1043, p1044, p1045, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c4 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001) := by
        intro h
        obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c5 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001) := by
        intro h
        obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn8 hn9 hn10 hn11 hn12]
      show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
      have hn13 : ¬ c1 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)) := by
        intro h
        obtain ⟨p1052, p1053, p1054, p1055, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)) := by
        intro h
        obtain ⟨p1056, p1057, p1058, p1059, p1060, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)) := by
        intro h
        obtain ⟨p1061, p1062, p1063, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)) := by
        intro h
        obtain ⟨p1064, p1065, p1066, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)) := by
        intro h
        obtain ⟨p1067, p1068, p1069, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
      have hn18 : ¬ c1 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001))) := by
        intro h
        obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001))) := by
        intro h
        obtain ⟨p1074, p1075, p1076, p1077, p1078, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001))) := by
        intro h
        obtain ⟨p1079, p1080, p1081, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c4 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001))) := by
        intro h
        obtain ⟨p1082, p1083, p1084, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c5 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001))) := by
        intro h
        obtain ⟨p1085, p1086, p1087, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
      have hn23 : ¬ c1 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := by
        intro h
        obtain ⟨p1088, p1089, p1090, p1091, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy24 : c2 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1001 p1001)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := c2_intro p1001 p1000 (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1003 (node p1001 p1001)
      rw [op_c2 hn23 hy24]
      show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
      rfl
    · have hn25 : ¬ c2 v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) := by
        intro h
        obtain ⟨p1097, p1098, p1099, p1100, p1101, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node p1097 p1097) p1001 p1002 p1101
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm26 : c3 v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
      · obtain ⟨p1106, p1107, p1108, ea26, eb26⟩ := c3_elim hm26
        have e26_0 : (node (node p1106 p1106) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node (node p1106 p1106) (node p1106 p1106)) p1108))) = v2 := by grind
        subst e26_0
        have e26_1 : (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) = p1107 := by grind
        subst e26_1
        rw [op_c3 hm7 hn25 hm26]
        show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
        have hn27 : ¬ c1 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)) := by
          intro h
          obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)) := by
          intro h
          obtain ⟨p1120, p1121, p1122, p1123, p1124, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c3 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)) := by
          intro h
          obtain ⟨p1125, p1126, p1127, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c4 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)) := by
          intro h
          obtain ⟨p1128, p1129, p1130, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c5 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)) := by
          intro h
          obtain ⟨p1131, p1132, p1133, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn27 hn28 hn29 hn30 hn31]
        show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
        have hn32 : ¬ c1 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))) := by
          intro h
          obtain ⟨p1134, p1135, p1136, p1137, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, p1142, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))) := by
          intro h
          obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c5 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))) := by
          intro h
          obtain ⟨p1149, p1150, p1151, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35 hn36]
        show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
        have hn37 : ¬ c1 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)))) := by
          intro h
          obtain ⟨p1152, p1153, p1154, p1155, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)))) := by
          intro h
          obtain ⟨p1156, p1157, p1158, p1159, p1160, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)))) := by
          intro h
          obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c4 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)))) := by
          intro h
          obtain ⟨p1164, p1165, p1166, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c5 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106)))) := by
          intro h
          obtain ⟨p1167, p1168, p1169, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn37 hn38 hn39 hn40 hn41]
        show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
        have hn42 : ¬ c1 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := by
          intro h
          obtain ⟨p1170, p1171, p1172, p1173, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy43 : c2 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1106 p1106) (node p1106 p1106))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := c2_intro p1001 p1000 (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1003 (node (node p1106 p1106) (node p1106 p1106))
        rw [op_c2 hn42 hy43]
        show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
        rfl
      · by_cases hm44 : c4 v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
        · obtain ⟨p1179, p1180, p1181, ea44, eb44⟩ := c4_elim hm44
          have e44_0 : (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node p1180 p1180)) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1180 p1180) p1181))) = v2 := by grind
          subst e44_0
          have e44_1 : (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) = p1179 := by grind
          subst e44_1
          rw [op_c4 hm7 hn25 hm26 hm44]
          show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
          have hn45 : ¬ c1 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180) := by
            intro h
            obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180) := by
            intro h
            obtain ⟨p1196, p1197, p1198, p1199, p1200, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180) := by
            intro h
            obtain ⟨p1201, p1202, p1203, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180) := by
            intro h
            obtain ⟨p1204, p1205, p1206, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn49 : ¬ c5 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180) := by
            intro h
            obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48 hn49]
          show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
          have hn50 : ¬ c1 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)) := by
            intro h
            obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c2 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)) := by
            intro h
            obtain ⟨p1214, p1215, p1216, p1217, p1218, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c3 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)) := by
            intro h
            obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn53 : ¬ c4 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)) := by
            intro h
            obtain ⟨p1222, p1223, p1224, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c5 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)) := by
            intro h
            obtain ⟨p1225, p1226, p1227, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn50 hn51 hn52 hn53 hn54]
          show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
          have hn55 : ¬ c1 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180))) := by
            intro h
            obtain ⟨p1228, p1229, p1230, p1231, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn56 : ¬ c2 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180))) := by
            intro h
            obtain ⟨p1232, p1233, p1234, p1235, p1236, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn57 : ¬ c3 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180))) := by
            intro h
            obtain ⟨p1237, p1238, p1239, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn58 : ¬ c4 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180))) := by
            intro h
            obtain ⟨p1240, p1241, p1242, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c5 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180))) := by
            intro h
            obtain ⟨p1243, p1244, p1245, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn55 hn56 hn57 hn58 hn59]
          show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
          have hn60 : ¬ c1 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := by
            intro h
            obtain ⟨p1246, p1247, p1248, p1249, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy61 : c2 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1180 p1180)))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := c2_intro p1001 p1000 (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1003 (node p1180 p1180)
          rw [op_c2 hn60 hy61]
          show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
          rfl
        · by_cases hm62 : c5 v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
          · obtain ⟨p1255, p1256, p1257, ea62, eb62⟩ := c5_elim hm62
            have e62_0 : (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1256) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node p1256 (node p1257 p1256)))) = v2 := by grind
            subst e62_0
            have e62_1 : (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) = p1255 := by grind
            subst e62_1
            rw [op_c5 hm7 hn25 hm26 hm44 hm62]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn63 : ¬ c1 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256 := by
              intro h
              obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn64 : ¬ c2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256 := by
              intro h
              obtain ⟨p1275, p1276, p1277, p1278, p1279, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn65 : ¬ c3 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256 := by
              intro h
              obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn66 : ¬ c4 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256 := by
              intro h
              obtain ⟨p1283, p1284, p1285, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn67 : ¬ c5 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256 := by
              intro h
              obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn63 hn64 hn65 hn66 hn67]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn68 : ¬ c1 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256) := by
              intro h
              obtain ⟨p1289, p1290, p1291, p1292, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c2 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256) := by
              intro h
              obtain ⟨p1293, p1294, p1295, p1296, p1297, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn70 : ¬ c3 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256) := by
              intro h
              obtain ⟨p1298, p1299, p1300, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c4 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256) := by
              intro h
              obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c5 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256) := by
              intro h
              obtain ⟨p1304, p1305, p1306, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn68 hn69 hn70 hn71 hn72]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn73 : ¬ c1 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256)) := by
              intro h
              obtain ⟨p1307, p1308, p1309, p1310, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn74 : ¬ c2 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256)) := by
              intro h
              obtain ⟨p1311, p1312, p1313, p1314, p1315, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c3 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256)) := by
              intro h
              obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c4 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256)) := by
              intro h
              obtain ⟨p1319, p1320, p1321, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c5 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256)) := by
              intro h
              obtain ⟨p1322, p1323, p1324, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn73 hn74 hn75 hn76 hn77]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn78 : ¬ c1 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := by
              intro h
              obtain ⟨p1325, p1326, p1327, p1328, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy79 : c2 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) p1256))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := c2_intro p1001 p1000 (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1003 p1256
            rw [op_c2 hn78 hy79]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
            rfl
          · rw [op_free hm7 hn25 hm26 hm44 hm62]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (op (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn80 : ¬ c1 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))) := by
              intro h
              obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, p1341, p1342, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c3 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))) := by
              intro h
              obtain ⟨p1343, p1344, p1345, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn83 : ¬ c4 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))) := by
              intro h
              obtain ⟨p1346, p1347, p1348, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c5 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))) := by
              intro h
              obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn80 hn81 hn82 hn83 hn84]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (op (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn85 : ¬ c1 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))) := by
              intro h
              obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn86 : ¬ c2 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))) := by
              intro h
              obtain ⟨p1356, p1357, p1358, p1359, p1360, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c3 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))) := by
              intro h
              obtain ⟨p1361, p1362, p1363, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn88 : ¬ c4 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))) := by
              intro h
              obtain ⟨p1364, p1365, p1366, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn89 : ¬ c5 (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))) := by
              intro h
              obtain ⟨p1367, p1368, p1369, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn85 hn86 hn87 hn88 hn89]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (op (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn90 : ¬ c1 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))))) := by
              intro h
              obtain ⟨p1370, p1371, p1372, p1373, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c2 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))))) := by
              intro h
              obtain ⟨p1374, p1375, p1376, p1377, p1378, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c3 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))))) := by
              intro h
              obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn93 : ¬ c4 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))))) := by
              intro h
              obtain ⟨p1382, p1383, p1384, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c5 (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))))) := by
              intro h
              obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn90 hn91 hn92 hn93 hn94]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (op (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))))
            have hn95 : ¬ c1 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := by
              intro h
              obtain ⟨p1388, p1389, p1390, p1391, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy96 : c2 (node (node p1001 p1001) (node (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))))) (node (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003))) (node p1000 (node (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) (node (node p1001 p1001) p1003)))) := c2_intro p1001 p1000 (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) p1003 (node v2 (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))))
            rw [op_c2 hn95 hy96]
            show (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000))))) = (node (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))) (node (node p1001 p1000) (node (node p1001 p1001) (node p1000 (node p1002 p1000)))))
            rfl
  · by_cases hm97 : c2 v1 v0
    · obtain ⟨p1397, p1398, p1399, p1400, p1401, ea97, eb97⟩ := c2_elim hm97
      have e97_0 : (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = v0 := by grind
      subst e97_0
      have e97_1 : (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) = v1 := by grind
      subst e97_1
      rw [op_c2 hm1 hm97]
      show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (op (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (op v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (op (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
      have hn98 : ¬ c1 (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) := by
        intro h
        obtain ⟨p1411, p1412, p1413, p1414, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn99 : ¬ c2 (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) := by
        intro h
        obtain ⟨p1415, p1416, p1417, p1418, p1419, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn100 : ¬ c3 (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) := by
        intro h
        obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn101 : ¬ c4 (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) := by
        intro h
        obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn102 : ¬ c5 (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) := by
        intro h
        obtain ⟨p1426, p1427, p1428, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn98 hn99 hn100 hn101 hn102]
      show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (op v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
      have hn103 : ¬ c1 v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) := by
        intro h
        obtain ⟨p1429, p1430, p1431, p1432, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node p1397 p1397) p1399 p1431 p1401
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm104 : c2 v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
      · obtain ⟨p1437, p1438, p1439, p1440, p1441, ea104, eb104⟩ := c2_elim hm104
        have e104_0 : (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1441))) = v2 := by grind
        subst e104_0
        have e104_1 : p1397 = p1437 := by grind
        subst e104_1
        have e104_2 : p1398 = p1438 := by grind
        subst e104_2
        have e104_3 : p1399 = p1439 := by grind
        subst e104_3
        have e104_4 : p1400 = p1440 := by grind
        subst e104_4
        rw [op_c2 hn103 hm104]
        show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
        have hn105 : ¬ c1 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399) := by
          intro h
          obtain ⟨p1451, p1452, p1453, p1454, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399) := by
          intro h
          obtain ⟨p1455, p1456, p1457, p1458, p1459, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c3 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399) := by
          intro h
          obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn108 : ¬ c4 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399) := by
          intro h
          obtain ⟨p1463, p1464, p1465, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn109 : ¬ c5 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399) := by
          intro h
          obtain ⟨p1466, p1467, p1468, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn105 hn106 hn107 hn108 hn109]
        show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
        have hn110 : ¬ c1 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)) := by
          intro h
          obtain ⟨p1469, p1470, p1471, p1472, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn111 : ¬ c2 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)) := by
          intro h
          obtain ⟨p1473, p1474, p1475, p1476, p1477, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn112 : ¬ c3 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)) := by
          intro h
          obtain ⟨p1478, p1479, p1480, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn113 : ¬ c4 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)) := by
          intro h
          obtain ⟨p1481, p1482, p1483, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn114 : ¬ c5 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)) := by
          intro h
          obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn110 hn111 hn112 hn113 hn114]
        show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
        have hn115 : ¬ c1 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399))) := by
          intro h
          obtain ⟨p1487, p1488, p1489, p1490, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn116 : ¬ c2 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399))) := by
          intro h
          obtain ⟨p1491, p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn117 : ¬ c3 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399))) := by
          intro h
          obtain ⟨p1496, p1497, p1498, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn118 : ¬ c4 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399))) := by
          intro h
          obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn119 : ¬ c5 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399))) := by
          intro h
          obtain ⟨p1502, p1503, p1504, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn115 hn116 hn117 hn118 hn119]
        show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
        have hn120 : ¬ c1 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := by
          intro h
          obtain ⟨p1505, p1506, p1507, p1508, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy121 : c2 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1399 p1399)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := c2_intro p1399 (node p1397 p1397) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1401 (node p1399 p1399)
        rw [op_c2 hn120 hy121]
        show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
        rfl
      · by_cases hm122 : c3 v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
        · obtain ⟨p1514, p1515, p1516, ea122, eb122⟩ := c3_elim hm122
          have e122_0 : (node (node p1514 p1514) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node (node p1514 p1514) (node p1514 p1514)) p1516))) = v2 := by grind
          subst e122_0
          have e122_1 : (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) = p1515 := by grind
          subst e122_1
          rw [op_c3 hn103 hm104 hm122]
          show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
          have hn123 : ¬ c1 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)) := by
            intro h
            obtain ⟨p1529, p1530, p1531, p1532, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)) := by
            intro h
            obtain ⟨p1533, p1534, p1535, p1536, p1537, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)) := by
            intro h
            obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)) := by
            intro h
            obtain ⟨p1541, p1542, p1543, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c5 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)) := by
            intro h
            obtain ⟨p1544, p1545, p1546, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126 hn127]
          show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
          have hn128 : ¬ c1 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))) := by
            intro h
            obtain ⟨p1547, p1548, p1549, p1550, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c2 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))) := by
            intro h
            obtain ⟨p1551, p1552, p1553, p1554, p1555, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c3 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))) := by
            intro h
            obtain ⟨p1556, p1557, p1558, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c4 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))) := by
            intro h
            obtain ⟨p1559, p1560, p1561, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c5 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))) := by
            intro h
            obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn128 hn129 hn130 hn131 hn132]
          show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
          have hn133 : ¬ c1 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)))) := by
            intro h
            obtain ⟨p1565, p1566, p1567, p1568, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c2 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)))) := by
            intro h
            obtain ⟨p1569, p1570, p1571, p1572, p1573, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c3 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)))) := by
            intro h
            obtain ⟨p1574, p1575, p1576, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c4 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)))) := by
            intro h
            obtain ⟨p1577, p1578, p1579, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn137 : ¬ c5 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514)))) := by
            intro h
            obtain ⟨p1580, p1581, p1582, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn133 hn134 hn135 hn136 hn137]
          show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
          have hn138 : ¬ c1 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := by
            intro h
            obtain ⟨p1583, p1584, p1585, p1586, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy139 : c2 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1514 p1514) (node p1514 p1514))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := c2_intro p1399 (node p1397 p1397) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1401 (node (node p1514 p1514) (node p1514 p1514))
          rw [op_c2 hn138 hy139]
          show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
          rfl
        · by_cases hm140 : c4 v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
          · obtain ⟨p1592, p1593, p1594, ea140, eb140⟩ := c4_elim hm140
            have e140_0 : (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1593 p1593)) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1593 p1593) p1594))) = v2 := by grind
            subst e140_0
            have e140_1 : (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) = p1592 := by grind
            subst e140_1
            rw [op_c4 hn103 hm104 hm122 hm140]
            show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
            have hn141 : ¬ c1 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593) := by
              intro h
              obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593) := by
              intro h
              obtain ⟨p1614, p1615, p1616, p1617, p1618, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c3 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593) := by
              intro h
              obtain ⟨p1619, p1620, p1621, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c4 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593) := by
              intro h
              obtain ⟨p1622, p1623, p1624, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c5 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593) := by
              intro h
              obtain ⟨p1625, p1626, p1627, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn141 hn142 hn143 hn144 hn145]
            show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
            have hn146 : ¬ c1 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)) := by
              intro h
              obtain ⟨p1628, p1629, p1630, p1631, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c2 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)) := by
              intro h
              obtain ⟨p1632, p1633, p1634, p1635, p1636, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn148 : ¬ c3 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)) := by
              intro h
              obtain ⟨p1637, p1638, p1639, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn149 : ¬ c4 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)) := by
              intro h
              obtain ⟨p1640, p1641, p1642, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c5 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)) := by
              intro h
              obtain ⟨p1643, p1644, p1645, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn146 hn147 hn148 hn149 hn150]
            show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
            have hn151 : ¬ c1 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593))) := by
              intro h
              obtain ⟨p1646, p1647, p1648, p1649, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c2 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593))) := by
              intro h
              obtain ⟨p1650, p1651, p1652, p1653, p1654, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c3 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593))) := by
              intro h
              obtain ⟨p1655, p1656, p1657, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c4 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593))) := by
              intro h
              obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c5 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593))) := by
              intro h
              obtain ⟨p1661, p1662, p1663, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn151 hn152 hn153 hn154 hn155]
            show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
            have hn156 : ¬ c1 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := by
              intro h
              obtain ⟨p1664, p1665, p1666, p1667, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy157 : c2 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1593 p1593)))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := c2_intro p1399 (node p1397 p1397) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1401 (node p1593 p1593)
            rw [op_c2 hn156 hy157]
            show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
            rfl
          · by_cases hm158 : c5 v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
            · obtain ⟨p1673, p1674, p1675, ea158, eb158⟩ := c5_elim hm158
              have e158_0 : (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1674) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node p1674 (node p1675 p1674)))) = v2 := by grind
              subst e158_0
              have e158_1 : (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) = p1673 := by grind
              subst e158_1
              rw [op_c5 hn103 hm104 hm122 hm140 hm158]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn159 : ¬ c1 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674 := by
                intro h
                obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn160 : ¬ c2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674 := by
                intro h
                obtain ⟨p1698, p1699, p1700, p1701, p1702, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn161 : ¬ c3 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674 := by
                intro h
                obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn162 : ¬ c4 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674 := by
                intro h
                obtain ⟨p1706, p1707, p1708, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn163 : ¬ c5 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674 := by
                intro h
                obtain ⟨p1709, p1710, p1711, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn159 hn160 hn161 hn162 hn163]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn164 : ¬ c1 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674) := by
                intro h
                obtain ⟨p1712, p1713, p1714, p1715, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn165 : ¬ c2 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674) := by
                intro h
                obtain ⟨p1716, p1717, p1718, p1719, p1720, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn166 : ¬ c3 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674) := by
                intro h
                obtain ⟨p1721, p1722, p1723, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn167 : ¬ c4 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674) := by
                intro h
                obtain ⟨p1724, p1725, p1726, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn168 : ¬ c5 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674) := by
                intro h
                obtain ⟨p1727, p1728, p1729, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn164 hn165 hn166 hn167 hn168]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn169 : ¬ c1 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674)) := by
                intro h
                obtain ⟨p1730, p1731, p1732, p1733, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn170 : ¬ c2 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674)) := by
                intro h
                obtain ⟨p1734, p1735, p1736, p1737, p1738, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn171 : ¬ c3 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674)) := by
                intro h
                obtain ⟨p1739, p1740, p1741, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn172 : ¬ c4 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674)) := by
                intro h
                obtain ⟨p1742, p1743, p1744, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn173 : ¬ c5 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674)) := by
                intro h
                obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn169 hn170 hn171 hn172 hn173]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn174 : ¬ c1 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := by
                intro h
                obtain ⟨p1748, p1749, p1750, p1751, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy175 : c2 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) p1674))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := c2_intro p1399 (node p1397 p1397) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1401 p1674
              rw [op_c2 hn174 hy175]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
              rfl
            · rw [op_free hn103 hm104 hm122 hm140 hm158]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (op (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn176 : ¬ c1 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))) := by
                intro h
                obtain ⟨p1757, p1758, p1759, p1760, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn177 : ¬ c2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))) := by
                intro h
                obtain ⟨p1761, p1762, p1763, p1764, p1765, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn178 : ¬ c3 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))) := by
                intro h
                obtain ⟨p1766, p1767, p1768, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn179 : ¬ c4 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))) := by
                intro h
                obtain ⟨p1769, p1770, p1771, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn180 : ¬ c5 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))) := by
                intro h
                obtain ⟨p1772, p1773, p1774, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn176 hn177 hn178 hn179 hn180]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (op (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn181 : ¬ c1 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))) := by
                intro h
                obtain ⟨p1775, p1776, p1777, p1778, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn182 : ¬ c2 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))) := by
                intro h
                obtain ⟨p1779, p1780, p1781, p1782, p1783, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn183 : ¬ c3 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))) := by
                intro h
                obtain ⟨p1784, p1785, p1786, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn184 : ¬ c4 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))) := by
                intro h
                obtain ⟨p1787, p1788, p1789, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn185 : ¬ c5 (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))) := by
                intro h
                obtain ⟨p1790, p1791, p1792, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn181 hn182 hn183 hn184 hn185]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (op (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn186 : ¬ c1 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))))) := by
                intro h
                obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c2 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))))) := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, p1801, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c3 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))))) := by
                intro h
                obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c4 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))))) := by
                intro h
                obtain ⟨p1805, p1806, p1807, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn190 : ¬ c5 (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))))) := by
                intro h
                obtain ⟨p1808, p1809, p1810, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn186 hn187 hn188 hn189 hn190]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (op (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))))
              have hn191 : ¬ c1 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := by
                intro h
                obtain ⟨p1811, p1812, p1813, p1814, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy192 : c2 (node (node p1399 p1399) (node (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))))) (node (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401))) (node (node p1397 p1397) (node (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) (node (node p1399 p1399) p1401)))) := c2_intro p1399 (node p1397 p1397) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) p1401 (node v2 (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))))
              rw [op_c2 hn191 hy192]
              show (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400)))) = (node (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))) (node p1398 (node (node p1399 p1399) (node (node p1397 p1397) p1400))))
              rfl
    · by_cases hm193 : c3 v1 v0
      · obtain ⟨p1820, p1821, p1822, ea193, eb193⟩ := c3_elim hm193
        have e193_0 : (node p1821 p1821) = v0 := by grind
        subst e193_0
        have e193_1 : (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) = v1 := by grind
        subst e193_1
        rw [op_c3 hm1 hm97 hm193]
        show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (op (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) (op v2 (node p1821 p1821))))) (op (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
        have hn194 : ¬ c1 (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) := by
          intro h
          obtain ⟨p1835, p1836, p1837, p1838, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn195 : ¬ c2 (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) := by
          intro h
          obtain ⟨p1839, p1840, p1841, p1842, p1843, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn196 : ¬ c3 (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) := by
          intro h
          obtain ⟨p1844, p1845, p1846, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn197 : ¬ c4 (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) := by
          intro h
          obtain ⟨p1847, p1848, p1849, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn198 : ¬ c5 (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) := by
          intro h
          obtain ⟨p1850, p1851, p1852, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn194 hn195 hn196 hn197 hn198]
        show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) (op v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
        by_cases hm199 : c1 v2 (node p1821 p1821)
        · obtain ⟨p1853, p1854, p1855, p1856, ea199, eb199⟩ := c1_elim hm199
          have e199_0 : (node p1853 (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node p1854 p1854) p1856))) = v2 := by grind
          subst e199_0
          have e199_1 : (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) = p1821 := by grind
          subst e199_1
          rw [op_c1 hm199]
          show (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
          have hn200 : ¬ c1 (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854) := by
            intro h
            obtain ⟨p1870, p1871, p1872, p1873, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn201 : ¬ c2 (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854) := by
            intro h
            obtain ⟨p1874, p1875, p1876, p1877, p1878, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn202 : ¬ c3 (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854) := by
            intro h
            obtain ⟨p1879, p1880, p1881, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn203 : ¬ c4 (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854) := by
            intro h
            obtain ⟨p1882, p1883, p1884, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn204 : ¬ c5 (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854) := by
            intro h
            obtain ⟨p1885, p1886, p1887, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn200 hn201 hn202 hn203 hn204]
          show (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
          have hn205 : ¬ c1 (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)) := by
            intro h
            obtain ⟨p1888, p1889, p1890, p1891, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn206 : ¬ c2 (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)) := by
            intro h
            obtain ⟨p1892, p1893, p1894, p1895, p1896, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn207 : ¬ c3 (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)) := by
            intro h
            obtain ⟨p1897, p1898, p1899, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn208 : ¬ c4 (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)) := by
            intro h
            obtain ⟨p1900, p1901, p1902, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn209 : ¬ c5 (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)) := by
            intro h
            obtain ⟨p1903, p1904, p1905, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn205 hn206 hn207 hn208 hn209]
          show (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
          have hn210 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854))) := by
            intro h
            obtain ⟨p1906, p1907, p1908, p1909, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn211 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854))) := by
            intro h
            obtain ⟨p1910, p1911, p1912, p1913, p1914, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn212 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854))) := by
            intro h
            obtain ⟨p1915, p1916, p1917, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn213 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854))) := by
            intro h
            obtain ⟨p1918, p1919, p1920, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn214 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854))) := by
            intro h
            obtain ⟨p1921, p1922, p1923, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn210 hn211 hn212 hn213 hn214]
          show (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
          have hn215 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
            intro h
            obtain ⟨p1924, p1925, p1926, p1927, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy216 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node p1854 p1854)))) (node (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) p1822 (node p1854 p1854)
          rw [op_c2 hn215 hy216]
          show (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853))))) = (node (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))) (node (node p1854 p1853) (node (node p1854 p1854) (node p1853 (node p1855 p1853)))))
          rfl
        · by_cases hm217 : c2 v2 (node p1821 p1821)
          · obtain ⟨p1933, p1934, p1935, p1936, p1937, ea217, eb217⟩ := c2_elim hm217
            have e217_0 : (node (node p1933 p1933) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node p1935 p1935) p1937))) = v2 := by grind
            subst e217_0
            have e217_1 : (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) = p1821 := by grind
            subst e217_1
            rw [op_c2 hm199 hm217]
            show (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
            have hn218 : ¬ c1 (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935) := by
              intro h
              obtain ⟨p1956, p1957, p1958, p1959, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn219 : ¬ c2 (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935) := by
              intro h
              obtain ⟨p1960, p1961, p1962, p1963, p1964, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c3 (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935) := by
              intro h
              obtain ⟨p1965, p1966, p1967, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn221 : ¬ c4 (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935) := by
              intro h
              obtain ⟨p1968, p1969, p1970, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn222 : ¬ c5 (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935) := by
              intro h
              obtain ⟨p1971, p1972, p1973, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn218 hn219 hn220 hn221 hn222]
            show (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
            have hn223 : ¬ c1 (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)) := by
              intro h
              obtain ⟨p1974, p1975, p1976, p1977, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c2 (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)) := by
              intro h
              obtain ⟨p1978, p1979, p1980, p1981, p1982, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c3 (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)) := by
              intro h
              obtain ⟨p1983, p1984, p1985, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c4 (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)) := by
              intro h
              obtain ⟨p1986, p1987, p1988, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn227 : ¬ c5 (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)) := by
              intro h
              obtain ⟨p1989, p1990, p1991, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn223 hn224 hn225 hn226 hn227]
            show (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
            have hn228 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935))) := by
              intro h
              obtain ⟨p1992, p1993, p1994, p1995, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935))) := by
              intro h
              obtain ⟨p1996, p1997, p1998, p1999, p2000, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn230 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935))) := by
              intro h
              obtain ⟨p2001, p2002, p2003, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn231 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935))) := by
              intro h
              obtain ⟨p2004, p2005, p2006, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn232 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935))) := by
              intro h
              obtain ⟨p2007, p2008, p2009, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn228 hn229 hn230 hn231 hn232]
            show (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
            have hn233 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
              intro h
              obtain ⟨p2010, p2011, p2012, p2013, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy234 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node p1935 p1935)))) (node (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) p1822 (node p1935 p1935)
            rw [op_c2 hn233 hy234]
            show (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936)))) = (node (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))) (node p1934 (node (node p1935 p1935) (node (node p1933 p1933) p1936))))
            rfl
          · by_cases hm235 : c3 v2 (node p1821 p1821)
            · obtain ⟨p2019, p2020, p2021, ea235, eb235⟩ := c3_elim hm235
              have e235_0 : (node (node p2019 p2019) (node (node p1821 p1821) (node (node (node p2019 p2019) (node p2019 p2019)) p2021))) = v2 := by grind
              subst e235_0
              have e235_1 : p1821 = p2020 := by grind
              subst e235_1
              rw [op_c3 hm199 hm217 hm235]
              show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
              have hn236 : ¬ c1 (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)) := by
                intro h
                obtain ⟨p2043, p2044, p2045, p2046, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn237 : ¬ c2 (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)) := by
                intro h
                obtain ⟨p2047, p2048, p2049, p2050, p2051, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn238 : ¬ c3 (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)) := by
                intro h
                obtain ⟨p2052, p2053, p2054, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn239 : ¬ c4 (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)) := by
                intro h
                obtain ⟨p2055, p2056, p2057, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn240 : ¬ c5 (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)) := by
                intro h
                obtain ⟨p2058, p2059, p2060, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn236 hn237 hn238 hn239 hn240]
              show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
              have hn241 : ¬ c1 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))) := by
                intro h
                obtain ⟨p2061, p2062, p2063, p2064, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn242 : ¬ c2 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))) := by
                intro h
                obtain ⟨p2065, p2066, p2067, p2068, p2069, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn243 : ¬ c3 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))) := by
                intro h
                obtain ⟨p2070, p2071, p2072, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn244 : ¬ c4 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))) := by
                intro h
                obtain ⟨p2073, p2074, p2075, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn245 : ¬ c5 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))) := by
                intro h
                obtain ⟨p2076, p2077, p2078, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn241 hn242 hn243 hn244 hn245]
              show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
              have hn246 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)))) := by
                intro h
                obtain ⟨p2079, p2080, p2081, p2082, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn247 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)))) := by
                intro h
                obtain ⟨p2083, p2084, p2085, p2086, p2087, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn248 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)))) := by
                intro h
                obtain ⟨p2088, p2089, p2090, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn249 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)))) := by
                intro h
                obtain ⟨p2091, p2092, p2093, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn250 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019)))) := by
                intro h
                obtain ⟨p2094, p2095, p2096, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn246 hn247 hn248 hn249 hn250]
              show (node p1821 p1821) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
              have hn251 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
                intro h
                obtain ⟨p2097, p2098, p2099, p2100, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy252 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node (node p2019 p2019) (node p2019 p2019))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) p1821 p1822 (node (node p2019 p2019) (node p2019 p2019))
              rw [op_c2 hn251 hy252]
              show (node p1821 p1821) = (node p1821 p1821)
              rfl
            · by_cases hm253 : c4 v2 (node p1821 p1821)
              · obtain ⟨p2106, p2107, p2108, ea253, eb253⟩ := c4_elim hm253
                have e253_0 : (node (node p1821 (node p2107 p2107)) (node (node p1821 p1821) (node (node p2107 p2107) p2108))) = v2 := by grind
                subst e253_0
                have e253_1 : p1821 = p2106 := by grind
                subst e253_1
                rw [op_c4 hm199 hm217 hm235 hm253]
                show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                have hn254 : ¬ c1 (node p1821 p1821) (node p2107 p2107) := by
                  intro h
                  obtain ⟨p2133, p2134, p2135, p2136, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn255 : ¬ c2 (node p1821 p1821) (node p2107 p2107) := by
                  intro h
                  obtain ⟨p2137, p2138, p2139, p2140, p2141, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn256 : ¬ c3 (node p1821 p1821) (node p2107 p2107) := by
                  intro h
                  obtain ⟨p2142, p2143, p2144, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn257 : ¬ c4 (node p1821 p1821) (node p2107 p2107) := by
                  intro h
                  obtain ⟨p2145, p2146, p2147, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn258 : ¬ c5 (node p1821 p1821) (node p2107 p2107) := by
                  intro h
                  obtain ⟨p2148, p2149, p2150, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn254 hn255 hn256 hn257 hn258]
                show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                have hn259 : ¬ c1 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)) := by
                  intro h
                  obtain ⟨p2151, p2152, p2153, p2154, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn260 : ¬ c2 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)) := by
                  intro h
                  obtain ⟨p2155, p2156, p2157, p2158, p2159, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn261 : ¬ c3 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)) := by
                  intro h
                  obtain ⟨p2160, p2161, p2162, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn262 : ¬ c4 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)) := by
                  intro h
                  obtain ⟨p2163, p2164, p2165, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn263 : ¬ c5 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)) := by
                  intro h
                  obtain ⟨p2166, p2167, p2168, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn259 hn260 hn261 hn262 hn263]
                show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                have hn264 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107))) := by
                  intro h
                  obtain ⟨p2169, p2170, p2171, p2172, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn265 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107))) := by
                  intro h
                  obtain ⟨p2173, p2174, p2175, p2176, p2177, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn266 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107))) := by
                  intro h
                  obtain ⟨p2178, p2179, p2180, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn267 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107))) := by
                  intro h
                  obtain ⟨p2181, p2182, p2183, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn268 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107))) := by
                  intro h
                  obtain ⟨p2184, p2185, p2186, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn264 hn265 hn266 hn267 hn268]
                show (node p1821 p1821) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                have hn269 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
                  intro h
                  obtain ⟨p2187, p2188, p2189, p2190, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy270 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node p2107 p2107)))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) p1821 p1822 (node p2107 p2107)
                rw [op_c2 hn269 hy270]
                show (node p1821 p1821) = (node p1821 p1821)
                rfl
              · by_cases hm271 : c5 v2 (node p1821 p1821)
                · obtain ⟨p2196, p2197, p2198, ea271, eb271⟩ := c5_elim hm271
                  have e271_0 : (node (node p1821 p2197) (node (node p1821 p1821) (node p2197 (node p2198 p2197)))) = v2 := by grind
                  subst e271_0
                  have e271_1 : p1821 = p2196 := by grind
                  subst e271_1
                  rw [op_c5 hm199 hm217 hm235 hm253 hm271]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn272 : ¬ c1 (node p1821 p1821) p2197 := by
                    intro h
                    obtain ⟨p2226, p2227, p2228, p2229, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn273 : ¬ c2 (node p1821 p1821) p2197 := by
                    intro h
                    obtain ⟨p2230, p2231, p2232, p2233, p2234, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn274 : ¬ c3 (node p1821 p1821) p2197 := by
                    intro h
                    obtain ⟨p2235, p2236, p2237, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn275 : ¬ c4 (node p1821 p1821) p2197 := by
                    intro h
                    obtain ⟨p2238, p2239, p2240, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn276 : ¬ c5 (node p1821 p1821) p2197 := by
                    intro h
                    obtain ⟨p2241, p2242, p2243, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn272 hn273 hn274 hn275 hn276]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn277 : ¬ c1 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197) := by
                    intro h
                    obtain ⟨p2244, p2245, p2246, p2247, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn278 : ¬ c2 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197) := by
                    intro h
                    obtain ⟨p2248, p2249, p2250, p2251, p2252, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn279 : ¬ c3 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197) := by
                    intro h
                    obtain ⟨p2253, p2254, p2255, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn280 : ¬ c4 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197) := by
                    intro h
                    obtain ⟨p2256, p2257, p2258, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn281 : ¬ c5 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197) := by
                    intro h
                    obtain ⟨p2259, p2260, p2261, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn277 hn278 hn279 hn280 hn281]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn282 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197)) := by
                    intro h
                    obtain ⟨p2262, p2263, p2264, p2265, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn283 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197)) := by
                    intro h
                    obtain ⟨p2266, p2267, p2268, p2269, p2270, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn284 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197)) := by
                    intro h
                    obtain ⟨p2271, p2272, p2273, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn285 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197)) := by
                    intro h
                    obtain ⟨p2274, p2275, p2276, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn286 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197)) := by
                    intro h
                    obtain ⟨p2277, p2278, p2279, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn282 hn283 hn284 hn285 hn286]
                  show (node p1821 p1821) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn287 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
                    intro h
                    obtain ⟨p2280, p2281, p2282, p2283, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy288 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) p2197))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) p1821 p1822 p2197
                  rw [op_c2 hn287 hy288]
                  show (node p1821 p1821) = (node p1821 p1821)
                  rfl
                · rw [op_free hm199 hm217 hm235 hm253 hm271]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (op (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn289 : ¬ c1 (node p1821 p1821) (node v2 (node p1821 p1821)) := by
                    intro h
                    obtain ⟨p2289, p2290, p2291, p2292, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn290 : ¬ c2 (node p1821 p1821) (node v2 (node p1821 p1821)) := by
                    intro h
                    obtain ⟨p2293, p2294, p2295, p2296, p2297, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn291 : ¬ c3 (node p1821 p1821) (node v2 (node p1821 p1821)) := by
                    intro h
                    obtain ⟨p2298, p2299, p2300, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn292 : ¬ c4 (node p1821 p1821) (node v2 (node p1821 p1821)) := by
                    intro h
                    obtain ⟨p2301, p2302, p2303, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn293 : ¬ c5 (node p1821 p1821) (node v2 (node p1821 p1821)) := by
                    intro h
                    obtain ⟨p2304, p2305, p2306, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn289 hn290 hn291 hn292 hn293]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (op (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn294 : ¬ c1 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))) := by
                    intro h
                    obtain ⟨p2307, p2308, p2309, p2310, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn295 : ¬ c2 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))) := by
                    intro h
                    obtain ⟨p2311, p2312, p2313, p2314, p2315, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn296 : ¬ c3 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))) := by
                    intro h
                    obtain ⟨p2316, p2317, p2318, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn297 : ¬ c4 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))) := by
                    intro h
                    obtain ⟨p2319, p2320, p2321, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn298 : ¬ c5 (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))) := by
                    intro h
                    obtain ⟨p2322, p2323, p2324, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn294 hn295 hn296 hn297 hn298]
                  show (node p1821 p1821) = (op (op (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn299 : ¬ c1 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821)))) := by
                    intro h
                    obtain ⟨p2325, p2326, p2327, p2328, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn300 : ¬ c2 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821)))) := by
                    intro h
                    obtain ⟨p2329, p2330, p2331, p2332, p2333, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn301 : ¬ c3 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821)))) := by
                    intro h
                    obtain ⟨p2334, p2335, p2336, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn302 : ¬ c4 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821)))) := by
                    intro h
                    obtain ⟨p2337, p2338, p2339, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn303 : ¬ c5 (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821)))) := by
                    intro h
                    obtain ⟨p2340, p2341, p2342, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn299 hn300 hn301 hn302 hn303]
                  show (node p1821 p1821) = (op (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))))
                  have hn304 : ¬ c1 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := by
                    intro h
                    obtain ⟨p2343, p2344, p2345, p2346, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy305 : c2 (node (node (node p1820 p1820) (node p1820 p1820)) (node (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) (node (node p1821 p1821) (node v2 (node p1821 p1821))))) (node (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822))) (node (node p1820 p1820) (node (node p1821 p1821) (node (node (node p1820 p1820) (node p1820 p1820)) p1822)))) := c2_intro (node p1820 p1820) (node p1820 p1820) p1821 p1822 (node v2 (node p1821 p1821))
                  rw [op_c2 hn304 hy305]
                  show (node p1821 p1821) = (node p1821 p1821)
                  rfl
      · by_cases hm306 : c4 v1 v0
        · obtain ⟨p2352, p2353, p2354, ea306, eb306⟩ := c4_elim hm306
          have e306_0 : (node p2352 p2352) = v0 := by grind
          subst e306_0
          have e306_1 : (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) = v1 := by grind
          subst e306_1
          rw [op_c4 hm1 hm97 hm193 hm306]
          show (node p2352 p2352) = (op (op (node p2353 p2353) (op (op (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) (op v2 (node p2352 p2352))))) (op (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
          have hn307 : ¬ c1 (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) := by
            intro h
            obtain ⟨p2370, p2371, p2372, p2373, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn308 : ¬ c2 (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) := by
            intro h
            obtain ⟨p2374, p2375, p2376, p2377, p2378, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn309 : ¬ c3 (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) := by
            intro h
            obtain ⟨p2379, p2380, p2381, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn310 : ¬ c4 (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) := by
            intro h
            obtain ⟨p2382, p2383, p2384, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn311 : ¬ c5 (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) := by
            intro h
            obtain ⟨p2385, p2386, p2387, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn307 hn308 hn309 hn310 hn311]
          show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) (op v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
          by_cases hm312 : c1 v2 (node p2352 p2352)
          · obtain ⟨p2388, p2389, p2390, p2391, ea312, eb312⟩ := c1_elim hm312
            have e312_0 : (node p2388 (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2389 p2389) p2391))) = v2 := by grind
            subst e312_0
            have e312_1 : (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) = p2352 := by grind
            subst e312_1
            rw [op_c1 hm312]
            show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (op (op (node p2353 p2353) (op (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (op (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))))
            have hn313 : ¬ c1 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389) := by
              intro h
              obtain ⟨p2408, p2409, p2410, p2411, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn314 : ¬ c2 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389) := by
              intro h
              obtain ⟨p2412, p2413, p2414, p2415, p2416, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn315 : ¬ c3 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389) := by
              intro h
              obtain ⟨p2417, p2418, p2419, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn316 : ¬ c4 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389) := by
              intro h
              obtain ⟨p2420, p2421, p2422, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn317 : ¬ c5 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389) := by
              intro h
              obtain ⟨p2423, p2424, p2425, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn313 hn314 hn315 hn316 hn317]
            show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (op (op (node p2353 p2353) (op (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))))
            have hn318 : ¬ c1 (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)) := by
              intro h
              obtain ⟨p2426, p2427, p2428, p2429, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn319 : ¬ c2 (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)) := by
              intro h
              obtain ⟨p2430, p2431, p2432, p2433, p2434, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn320 : ¬ c3 (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)) := by
              intro h
              obtain ⟨p2435, p2436, p2437, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn321 : ¬ c4 (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)) := by
              intro h
              obtain ⟨p2438, p2439, p2440, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn322 : ¬ c5 (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)) := by
              intro h
              obtain ⟨p2441, p2442, p2443, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn318 hn319 hn320 hn321 hn322]
            show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (op (op (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))))
            have hn323 : ¬ c1 (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389))) := by
              intro h
              obtain ⟨p2444, p2445, p2446, p2447, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn324 : ¬ c2 (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389))) := by
              intro h
              obtain ⟨p2448, p2449, p2450, p2451, p2452, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn325 : ¬ c3 (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389))) := by
              intro h
              obtain ⟨p2453, p2454, p2455, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn326 : ¬ c4 (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389))) := by
              intro h
              obtain ⟨p2456, p2457, p2458, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn327 : ¬ c5 (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389))) := by
              intro h
              obtain ⟨p2459, p2460, p2461, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn323 hn324 hn325 hn326 hn327]
            show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (op (node (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))))
            by_cases hm328 : c1 (node (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))))
            · obtain ⟨p2462, p2463, p2464, p2465, ea328, eb328⟩ := c1_elim hm328
              have e328_0 : (node p2464 (node p2353 p2353)) = p2354 := by grind
              subst e328_0
              have e328_1 : (node p2353 p2353) = p2462 := by grind
              subst e328_1
              have e328_2 : (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) = p2463 := by grind
              subst e328_2
              have e328_3 : (node p2389 p2389) = p2465 := by grind
              subst e328_3
              rw [op_c1 hm328]
              show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))))
              rfl
            · have hy329 : c2 (node (node p2353 p2353) (node (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node p2389 p2389)))) (node (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354))) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node p2353 p2353)) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) p2354 (node p2389 p2389)
              rw [op_c2 hm328 hy329]
              show (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388))))) = (node (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))) (node (node p2389 p2388) (node (node p2389 p2389) (node p2388 (node p2390 p2388)))))
              rfl
          · by_cases hm330 : c2 v2 (node p2352 p2352)
            · obtain ⟨p2487, p2488, p2489, p2490, p2491, ea330, eb330⟩ := c2_elim hm330
              have e330_0 : (node (node p2487 p2487) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2489 p2489) p2491))) = v2 := by grind
              subst e330_0
              have e330_1 : (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) = p2352 := by grind
              subst e330_1
              rw [op_c2 hm312 hm330]
              show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (op (op (node p2353 p2353) (op (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (op (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))))
              have hn331 : ¬ c1 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489) := by
                intro h
                obtain ⟨p2513, p2514, p2515, p2516, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn332 : ¬ c2 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489) := by
                intro h
                obtain ⟨p2517, p2518, p2519, p2520, p2521, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn333 : ¬ c3 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489) := by
                intro h
                obtain ⟨p2522, p2523, p2524, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn334 : ¬ c4 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489) := by
                intro h
                obtain ⟨p2525, p2526, p2527, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn335 : ¬ c5 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489) := by
                intro h
                obtain ⟨p2528, p2529, p2530, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn331 hn332 hn333 hn334 hn335]
              show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (op (op (node p2353 p2353) (op (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))))
              have hn336 : ¬ c1 (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)) := by
                intro h
                obtain ⟨p2531, p2532, p2533, p2534, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn337 : ¬ c2 (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)) := by
                intro h
                obtain ⟨p2535, p2536, p2537, p2538, p2539, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn338 : ¬ c3 (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)) := by
                intro h
                obtain ⟨p2540, p2541, p2542, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn339 : ¬ c4 (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)) := by
                intro h
                obtain ⟨p2543, p2544, p2545, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn340 : ¬ c5 (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)) := by
                intro h
                obtain ⟨p2546, p2547, p2548, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn336 hn337 hn338 hn339 hn340]
              show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (op (op (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))))
              have hn341 : ¬ c1 (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489))) := by
                intro h
                obtain ⟨p2549, p2550, p2551, p2552, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn342 : ¬ c2 (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489))) := by
                intro h
                obtain ⟨p2553, p2554, p2555, p2556, p2557, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn343 : ¬ c3 (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489))) := by
                intro h
                obtain ⟨p2558, p2559, p2560, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn344 : ¬ c4 (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489))) := by
                intro h
                obtain ⟨p2561, p2562, p2563, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn345 : ¬ c5 (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489))) := by
                intro h
                obtain ⟨p2564, p2565, p2566, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn341 hn342 hn343 hn344 hn345]
              show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (op (node (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))))
              by_cases hm346 : c1 (node (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))))
              · obtain ⟨p2567, p2568, p2569, p2570, ea346, eb346⟩ := c1_elim hm346
                have e346_0 : (node p2569 (node p2353 p2353)) = p2354 := by grind
                subst e346_0
                have e346_1 : (node p2353 p2353) = p2567 := by grind
                subst e346_1
                have e346_2 : (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) = p2568 := by grind
                subst e346_2
                have e346_3 : (node p2489 p2489) = p2570 := by grind
                subst e346_3
                rw [op_c1 hm346]
                show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))))
                rfl
              · have hy347 : c2 (node (node p2353 p2353) (node (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node p2489 p2489)))) (node (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354))) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2353 p2353)) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) p2354 (node p2489 p2489)
                rw [op_c2 hm346 hy347]
                show (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490)))) = (node (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))) (node p2488 (node (node p2489 p2489) (node (node p2487 p2487) p2490))))
                rfl
            · by_cases hm348 : c3 v2 (node p2352 p2352)
              · obtain ⟨p2596, p2597, p2598, ea348, eb348⟩ := c3_elim hm348
                have e348_0 : (node (node p2596 p2596) (node (node p2352 p2352) (node (node (node p2596 p2596) (node p2596 p2596)) p2598))) = v2 := by grind
                subst e348_0
                have e348_1 : p2352 = p2597 := by grind
                subst e348_1
                rw [op_c3 hm312 hm330 hm348]
                show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                have hn349 : ¬ c1 (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)) := by
                  intro h
                  obtain ⟨p2623, p2624, p2625, p2626, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn350 : ¬ c2 (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)) := by
                  intro h
                  obtain ⟨p2627, p2628, p2629, p2630, p2631, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn351 : ¬ c3 (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)) := by
                  intro h
                  obtain ⟨p2632, p2633, p2634, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn352 : ¬ c4 (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)) := by
                  intro h
                  obtain ⟨p2635, p2636, p2637, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn353 : ¬ c5 (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)) := by
                  intro h
                  obtain ⟨p2638, p2639, p2640, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn349 hn350 hn351 hn352 hn353]
                show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                have hn354 : ¬ c1 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))) := by
                  intro h
                  obtain ⟨p2641, p2642, p2643, p2644, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn355 : ¬ c2 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))) := by
                  intro h
                  obtain ⟨p2645, p2646, p2647, p2648, p2649, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn356 : ¬ c3 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))) := by
                  intro h
                  obtain ⟨p2650, p2651, p2652, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn357 : ¬ c4 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))) := by
                  intro h
                  obtain ⟨p2653, p2654, p2655, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn358 : ¬ c5 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))) := by
                  intro h
                  obtain ⟨p2656, p2657, p2658, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn354 hn355 hn356 hn357 hn358]
                show (node p2352 p2352) = (op (op (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                have hn359 : ¬ c1 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)))) := by
                  intro h
                  obtain ⟨p2659, p2660, p2661, p2662, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn360 : ¬ c2 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)))) := by
                  intro h
                  obtain ⟨p2663, p2664, p2665, p2666, p2667, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn361 : ¬ c3 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)))) := by
                  intro h
                  obtain ⟨p2668, p2669, p2670, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn362 : ¬ c4 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)))) := by
                  intro h
                  obtain ⟨p2671, p2672, p2673, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn363 : ¬ c5 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596)))) := by
                  intro h
                  obtain ⟨p2674, p2675, p2676, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn359 hn360 hn361 hn362 hn363]
                show (node p2352 p2352) = (op (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                by_cases hm364 : c1 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))))
                · obtain ⟨p2677, p2678, p2679, p2680, ea364, eb364⟩ := c1_elim hm364
                  have e364_0 : (node p2679 (node p2353 p2353)) = p2354 := by grind
                  subst e364_0
                  have e364_1 : (node p2353 p2353) = p2677 := by grind
                  subst e364_1
                  have e364_2 : p2352 = p2678 := by grind
                  subst e364_2
                  have e364_3 : (node (node p2596 p2596) (node p2596 p2596)) = p2680 := by grind
                  subst e364_3
                  rw [op_c1 hm364]
                  show (node p2352 p2352) = (node p2352 p2352)
                  rfl
                · have hy365 : c2 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node (node p2596 p2596) (node p2596 p2596))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node p2352 (node p2353 p2353)) p2352 p2354 (node (node p2596 p2596) (node p2596 p2596))
                  rw [op_c2 hm364 hy365]
                  show (node p2352 p2352) = (node p2352 p2352)
                  rfl
              · by_cases hm366 : c4 v2 (node p2352 p2352)
                · obtain ⟨p2711, p2712, p2713, ea366, eb366⟩ := c4_elim hm366
                  have e366_0 : (node (node p2352 (node p2712 p2712)) (node (node p2352 p2352) (node (node p2712 p2712) p2713))) = v2 := by grind
                  subst e366_0
                  have e366_1 : p2352 = p2711 := by grind
                  subst e366_1
                  rw [op_c4 hm312 hm330 hm348 hm366]
                  show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                  have hn367 : ¬ c1 (node p2352 p2352) (node p2712 p2712) := by
                    intro h
                    obtain ⟨p2741, p2742, p2743, p2744, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn368 : ¬ c2 (node p2352 p2352) (node p2712 p2712) := by
                    intro h
                    obtain ⟨p2745, p2746, p2747, p2748, p2749, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn369 : ¬ c3 (node p2352 p2352) (node p2712 p2712) := by
                    intro h
                    obtain ⟨p2750, p2751, p2752, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn370 : ¬ c4 (node p2352 p2352) (node p2712 p2712) := by
                    intro h
                    obtain ⟨p2753, p2754, p2755, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn371 : ¬ c5 (node p2352 p2352) (node p2712 p2712) := by
                    intro h
                    obtain ⟨p2756, p2757, p2758, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn367 hn368 hn369 hn370 hn371]
                  show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                  have hn372 : ¬ c1 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)) := by
                    intro h
                    obtain ⟨p2759, p2760, p2761, p2762, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn373 : ¬ c2 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)) := by
                    intro h
                    obtain ⟨p2763, p2764, p2765, p2766, p2767, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn374 : ¬ c3 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)) := by
                    intro h
                    obtain ⟨p2768, p2769, p2770, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn375 : ¬ c4 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)) := by
                    intro h
                    obtain ⟨p2771, p2772, p2773, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn376 : ¬ c5 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)) := by
                    intro h
                    obtain ⟨p2774, p2775, p2776, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn372 hn373 hn374 hn375 hn376]
                  show (node p2352 p2352) = (op (op (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                  have hn377 : ¬ c1 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712))) := by
                    intro h
                    obtain ⟨p2777, p2778, p2779, p2780, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn378 : ¬ c2 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712))) := by
                    intro h
                    obtain ⟨p2781, p2782, p2783, p2784, p2785, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn379 : ¬ c3 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712))) := by
                    intro h
                    obtain ⟨p2786, p2787, p2788, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn380 : ¬ c4 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712))) := by
                    intro h
                    obtain ⟨p2789, p2790, p2791, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn381 : ¬ c5 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712))) := by
                    intro h
                    obtain ⟨p2792, p2793, p2794, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn377 hn378 hn379 hn380 hn381]
                  show (node p2352 p2352) = (op (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                  by_cases hm382 : c1 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))))
                  · obtain ⟨p2795, p2796, p2797, p2798, ea382, eb382⟩ := c1_elim hm382
                    have e382_0 : (node p2797 (node p2353 p2353)) = p2354 := by grind
                    subst e382_0
                    have e382_1 : (node p2353 p2353) = p2795 := by grind
                    subst e382_1
                    have e382_2 : p2352 = p2796 := by grind
                    subst e382_2
                    have e382_3 : (node p2712 p2712) = p2798 := by grind
                    subst e382_3
                    rw [op_c1 hm382]
                    show (node p2352 p2352) = (node p2352 p2352)
                    rfl
                  · have hy383 : c2 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node p2712 p2712)))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node p2352 (node p2353 p2353)) p2352 p2354 (node p2712 p2712)
                    rw [op_c2 hm382 hy383]
                    show (node p2352 p2352) = (node p2352 p2352)
                    rfl
                · by_cases hm384 : c5 v2 (node p2352 p2352)
                  · obtain ⟨p2832, p2833, p2834, ea384, eb384⟩ := c5_elim hm384
                    have e384_0 : (node (node p2352 p2833) (node (node p2352 p2352) (node p2833 (node p2834 p2833)))) = v2 := by grind
                    subst e384_0
                    have e384_1 : p2352 = p2832 := by grind
                    subst e384_1
                    rw [op_c5 hm312 hm330 hm348 hm366 hm384]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn385 : ¬ c1 (node p2352 p2352) p2833 := by
                      intro h
                      obtain ⟨p2865, p2866, p2867, p2868, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn386 : ¬ c2 (node p2352 p2352) p2833 := by
                      intro h
                      obtain ⟨p2869, p2870, p2871, p2872, p2873, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn387 : ¬ c3 (node p2352 p2352) p2833 := by
                      intro h
                      obtain ⟨p2874, p2875, p2876, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn388 : ¬ c4 (node p2352 p2352) p2833 := by
                      intro h
                      obtain ⟨p2877, p2878, p2879, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn389 : ¬ c5 (node p2352 p2352) p2833 := by
                      intro h
                      obtain ⟨p2880, p2881, p2882, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn385 hn386 hn387 hn388 hn389]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn390 : ¬ c1 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833) := by
                      intro h
                      obtain ⟨p2883, p2884, p2885, p2886, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn391 : ¬ c2 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833) := by
                      intro h
                      obtain ⟨p2887, p2888, p2889, p2890, p2891, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn392 : ¬ c3 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833) := by
                      intro h
                      obtain ⟨p2892, p2893, p2894, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn393 : ¬ c4 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833) := by
                      intro h
                      obtain ⟨p2895, p2896, p2897, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn394 : ¬ c5 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833) := by
                      intro h
                      obtain ⟨p2898, p2899, p2900, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn390 hn391 hn392 hn393 hn394]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn395 : ¬ c1 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833)) := by
                      intro h
                      obtain ⟨p2901, p2902, p2903, p2904, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn396 : ¬ c2 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833)) := by
                      intro h
                      obtain ⟨p2905, p2906, p2907, p2908, p2909, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn397 : ¬ c3 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833)) := by
                      intro h
                      obtain ⟨p2910, p2911, p2912, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn398 : ¬ c4 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833)) := by
                      intro h
                      obtain ⟨p2913, p2914, p2915, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn399 : ¬ c5 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833)) := by
                      intro h
                      obtain ⟨p2916, p2917, p2918, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn395 hn396 hn397 hn398 hn399]
                    show (node p2352 p2352) = (op (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    by_cases hm400 : c1 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))))
                    · obtain ⟨p2919, p2920, p2921, p2922, ea400, eb400⟩ := c1_elim hm400
                      have e400_0 : (node p2921 (node p2353 p2353)) = p2354 := by grind
                      subst e400_0
                      have e400_1 : (node p2353 p2353) = p2919 := by grind
                      subst e400_1
                      have e400_2 : p2352 = p2920 := by grind
                      subst e400_2
                      have e400_3 : p2833 = p2922 := by grind
                      subst e400_3
                      rw [op_c1 hm400]
                      show (node p2352 p2352) = (node p2352 p2352)
                      rfl
                    · have hy401 : c2 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) p2833))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node p2352 (node p2353 p2353)) p2352 p2354 p2833
                      rw [op_c2 hm400 hy401]
                      show (node p2352 p2352) = (node p2352 p2352)
                      rfl
                  · rw [op_free hm312 hm330 hm348 hm366 hm384]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (op (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn402 : ¬ c1 (node p2352 p2352) (node v2 (node p2352 p2352)) := by
                      intro h
                      obtain ⟨p2959, p2960, p2961, p2962, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn403 : ¬ c2 (node p2352 p2352) (node v2 (node p2352 p2352)) := by
                      intro h
                      obtain ⟨p2963, p2964, p2965, p2966, p2967, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn404 : ¬ c3 (node p2352 p2352) (node v2 (node p2352 p2352)) := by
                      intro h
                      obtain ⟨p2968, p2969, p2970, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn405 : ¬ c4 (node p2352 p2352) (node v2 (node p2352 p2352)) := by
                      intro h
                      obtain ⟨p2971, p2972, p2973, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn406 : ¬ c5 (node p2352 p2352) (node v2 (node p2352 p2352)) := by
                      intro h
                      obtain ⟨p2974, p2975, p2976, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn402 hn403 hn404 hn405 hn406]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (op (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn407 : ¬ c1 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))) := by
                      intro h
                      obtain ⟨p2977, p2978, p2979, p2980, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn408 : ¬ c2 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))) := by
                      intro h
                      obtain ⟨p2981, p2982, p2983, p2984, p2985, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn409 : ¬ c3 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))) := by
                      intro h
                      obtain ⟨p2986, p2987, p2988, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn410 : ¬ c4 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))) := by
                      intro h
                      obtain ⟨p2989, p2990, p2991, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn411 : ¬ c5 (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))) := by
                      intro h
                      obtain ⟨p2992, p2993, p2994, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn407 hn408 hn409 hn410 hn411]
                    show (node p2352 p2352) = (op (op (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    have hn412 : ¬ c1 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352)))) := by
                      intro h
                      obtain ⟨p2995, p2996, p2997, p2998, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn413 : ¬ c2 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352)))) := by
                      intro h
                      obtain ⟨p2999, p3000, p3001, p3002, p3003, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn414 : ¬ c3 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352)))) := by
                      intro h
                      obtain ⟨p3004, p3005, p3006, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn415 : ¬ c4 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352)))) := by
                      intro h
                      obtain ⟨p3007, p3008, p3009, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn416 : ¬ c5 (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352)))) := by
                      intro h
                      obtain ⟨p3010, p3011, p3012, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn412 hn413 hn414 hn415 hn416]
                    show (node p2352 p2352) = (op (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))))
                    by_cases hm417 : c1 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))))
                    · obtain ⟨p3013, p3014, p3015, p3016, ea417, eb417⟩ := c1_elim hm417
                      have e417_0 : (node p3015 (node p2353 p2353)) = p2354 := by grind
                      subst e417_0
                      have e417_1 : (node p2353 p2353) = p3013 := by grind
                      subst e417_1
                      have e417_2 : p2352 = p3014 := by grind
                      subst e417_2
                      have e417_3 : (node v2 (node p2352 p2352)) = p3016 := by grind
                      subst e417_3
                      rw [op_c1 hm417]
                      show (node p2352 p2352) = (node p2352 p2352)
                      rfl
                    · have hy418 : c2 (node (node p2353 p2353) (node (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) (node (node p2352 p2352) (node v2 (node p2352 p2352))))) (node (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354))) (node (node p2352 (node p2353 p2353)) (node (node p2352 p2352) (node (node p2353 p2353) p2354)))) := c2_intro p2353 (node p2352 (node p2353 p2353)) p2352 p2354 (node v2 (node p2352 p2352))
                      rw [op_c2 hm417 hy418]
                      show (node p2352 p2352) = (node p2352 p2352)
                      rfl
        · by_cases hm419 : c5 v1 v0
          · obtain ⟨p3056, p3057, p3058, ea419, eb419⟩ := c5_elim hm419
            have e419_0 : (node p3056 p3056) = v0 := by grind
            subst e419_0
            have e419_1 : (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) = v1 := by grind
            subst e419_1
            rw [op_c5 hm1 hm97 hm193 hm306 hm419]
            show (node p3056 p3056) = (op (op p3057 (op (op (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) (op v2 (node p3056 p3056))))) (op (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
            have hn420 : ¬ c1 (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) := by
              intro h
              obtain ⟨p3077, p3078, p3079, p3080, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn421 : ¬ c2 (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) := by
              intro h
              obtain ⟨p3081, p3082, p3083, p3084, p3085, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn422 : ¬ c3 (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) := by
              intro h
              obtain ⟨p3086, p3087, p3088, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn423 : ¬ c4 (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) := by
              intro h
              obtain ⟨p3089, p3090, p3091, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn424 : ¬ c5 (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) := by
              intro h
              obtain ⟨p3092, p3093, p3094, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn420 hn421 hn422 hn423 hn424]
            show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) (op v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
            by_cases hm425 : c1 v2 (node p3056 p3056)
            · obtain ⟨p3095, p3096, p3097, p3098, ea425, eb425⟩ := c1_elim hm425
              have e425_0 : (node p3095 (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node (node p3096 p3096) p3098))) = v2 := by grind
              subst e425_0
              have e425_1 : (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) = p3056 := by grind
              subst e425_1
              rw [op_c1 hm425]
              show (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) = (op (op p3057 (op (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (op (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)))) (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))))
              have hn426 : ¬ c1 (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096) := by
                intro h
                obtain ⟨p3118, p3119, p3120, p3121, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn427 : ¬ c2 (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096) := by
                intro h
                obtain ⟨p3122, p3123, p3124, p3125, p3126, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn428 : ¬ c3 (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096) := by
                intro h
                obtain ⟨p3127, p3128, p3129, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn429 : ¬ c4 (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096) := by
                intro h
                obtain ⟨p3130, p3131, p3132, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn430 : ¬ c5 (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096) := by
                intro h
                obtain ⟨p3133, p3134, p3135, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn426 hn427 hn428 hn429 hn430]
              show (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) = (op (op p3057 (op (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)))) (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))))
              have hn431 : ¬ c1 (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)) := by
                intro h
                obtain ⟨p3136, p3137, p3138, p3139, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn432 : ¬ c2 (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)) := by
                intro h
                obtain ⟨p3140, p3141, p3142, p3143, p3144, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn433 : ¬ c3 (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)) := by
                intro h
                obtain ⟨p3145, p3146, p3147, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn434 : ¬ c4 (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)) := by
                intro h
                obtain ⟨p3148, p3149, p3150, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn435 : ¬ c5 (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)) := by
                intro h
                obtain ⟨p3151, p3152, p3153, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn431 hn432 hn433 hn434 hn435]
              show (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) = (op (op p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)))) (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))))
              have hn436 : ¬ c1 p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096))) := by
                intro h
                obtain ⟨p3154, p3155, p3156, p3157, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn437 : ¬ c2 p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096))) := by
                intro h
                obtain ⟨p3158, p3159, p3160, p3161, p3162, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn438 : ¬ c3 p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096))) := by
                intro h
                obtain ⟨p3163, p3164, p3165, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn439 : ¬ c4 p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096))) := by
                intro h
                obtain ⟨p3166, p3167, p3168, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn440 : ¬ c5 p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096))) := by
                intro h
                obtain ⟨p3169, p3170, p3171, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn436 hn437 hn438 hn439 hn440]
              show (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) = (op (node p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)))) (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))))
              have hy441 : c1 (node p3057 (node (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3096 p3096)))) (node (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057)))) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3057) (node (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) (node p3057 (node p3058 p3057))))) := c1_intro p3057 (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) p3058 (node p3096 p3096)
              rw [op_c1 hy441]
              show (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095))))) = (node (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))) (node (node p3096 p3095) (node (node p3096 p3096) (node p3095 (node p3097 p3095)))))
              rfl
            · by_cases hm442 : c2 v2 (node p3056 p3056)
              · obtain ⟨p3176, p3177, p3178, p3179, p3180, ea442, eb442⟩ := c2_elim hm442
                have e442_0 : (node (node p3176 p3176) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node (node p3178 p3178) p3180))) = v2 := by grind
                subst e442_0
                have e442_1 : (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) = p3056 := by grind
                subst e442_1
                rw [op_c2 hm425 hm442]
                show (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) = (op (op p3057 (op (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (op (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)))) (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))))
                have hn443 : ¬ c1 (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178) := by
                  intro h
                  obtain ⟨p3205, p3206, p3207, p3208, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn444 : ¬ c2 (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178) := by
                  intro h
                  obtain ⟨p3209, p3210, p3211, p3212, p3213, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn445 : ¬ c3 (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178) := by
                  intro h
                  obtain ⟨p3214, p3215, p3216, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn446 : ¬ c4 (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178) := by
                  intro h
                  obtain ⟨p3217, p3218, p3219, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn447 : ¬ c5 (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178) := by
                  intro h
                  obtain ⟨p3220, p3221, p3222, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn443 hn444 hn445 hn446 hn447]
                show (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) = (op (op p3057 (op (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)))) (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))))
                have hn448 : ¬ c1 (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)) := by
                  intro h
                  obtain ⟨p3223, p3224, p3225, p3226, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn449 : ¬ c2 (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)) := by
                  intro h
                  obtain ⟨p3227, p3228, p3229, p3230, p3231, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn450 : ¬ c3 (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)) := by
                  intro h
                  obtain ⟨p3232, p3233, p3234, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn451 : ¬ c4 (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)) := by
                  intro h
                  obtain ⟨p3235, p3236, p3237, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn452 : ¬ c5 (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)) := by
                  intro h
                  obtain ⟨p3238, p3239, p3240, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn448 hn449 hn450 hn451 hn452]
                show (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) = (op (op p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)))) (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))))
                have hn453 : ¬ c1 p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178))) := by
                  intro h
                  obtain ⟨p3241, p3242, p3243, p3244, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn454 : ¬ c2 p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178))) := by
                  intro h
                  obtain ⟨p3245, p3246, p3247, p3248, p3249, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn455 : ¬ c3 p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178))) := by
                  intro h
                  obtain ⟨p3250, p3251, p3252, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn456 : ¬ c4 p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178))) := by
                  intro h
                  obtain ⟨p3253, p3254, p3255, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn457 : ¬ c5 p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178))) := by
                  intro h
                  obtain ⟨p3256, p3257, p3258, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn453 hn454 hn455 hn456 hn457]
                show (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) = (op (node p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)))) (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))))
                have hy458 : c1 (node p3057 (node (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3178 p3178)))) (node (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057)))) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3057) (node (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) (node p3057 (node p3058 p3057))))) := c1_intro p3057 (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) p3058 (node p3178 p3178)
                rw [op_c1 hy458]
                show (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179)))) = (node (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))) (node p3177 (node (node p3178 p3178) (node (node p3176 p3176) p3179))))
                rfl
              · by_cases hm459 : c3 v2 (node p3056 p3056)
                · obtain ⟨p3263, p3264, p3265, ea459, eb459⟩ := c3_elim hm459
                  have e459_0 : (node (node p3263 p3263) (node (node p3056 p3056) (node (node (node p3263 p3263) (node p3263 p3263)) p3265))) = v2 := by grind
                  subst e459_0
                  have e459_1 : p3056 = p3264 := by grind
                  subst e459_1
                  rw [op_c3 hm425 hm442 hm459]
                  show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                  have hn460 : ¬ c1 (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)) := by
                    intro h
                    obtain ⟨p3293, p3294, p3295, p3296, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn461 : ¬ c2 (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)) := by
                    intro h
                    obtain ⟨p3297, p3298, p3299, p3300, p3301, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn462 : ¬ c3 (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)) := by
                    intro h
                    obtain ⟨p3302, p3303, p3304, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn463 : ¬ c4 (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)) := by
                    intro h
                    obtain ⟨p3305, p3306, p3307, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn464 : ¬ c5 (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)) := by
                    intro h
                    obtain ⟨p3308, p3309, p3310, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn460 hn461 hn462 hn463 hn464]
                  show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                  have hn465 : ¬ c1 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))) := by
                    intro h
                    obtain ⟨p3311, p3312, p3313, p3314, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn466 : ¬ c2 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))) := by
                    intro h
                    obtain ⟨p3315, p3316, p3317, p3318, p3319, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn467 : ¬ c3 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))) := by
                    intro h
                    obtain ⟨p3320, p3321, p3322, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn468 : ¬ c4 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))) := by
                    intro h
                    obtain ⟨p3323, p3324, p3325, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn469 : ¬ c5 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))) := by
                    intro h
                    obtain ⟨p3326, p3327, p3328, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn465 hn466 hn467 hn468 hn469]
                  show (node p3056 p3056) = (op (op p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                  have hn470 : ¬ c1 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)))) := by
                    intro h
                    obtain ⟨p3329, p3330, p3331, p3332, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn471 : ¬ c2 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)))) := by
                    intro h
                    obtain ⟨p3333, p3334, p3335, p3336, p3337, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn472 : ¬ c3 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)))) := by
                    intro h
                    obtain ⟨p3338, p3339, p3340, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn473 : ¬ c4 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)))) := by
                    intro h
                    obtain ⟨p3341, p3342, p3343, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn474 : ¬ c5 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263)))) := by
                    intro h
                    obtain ⟨p3344, p3345, p3346, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn470 hn471 hn472 hn473 hn474]
                  show (node p3056 p3056) = (op (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                  have hy475 : c1 (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node (node p3263 p3263) (node p3263 p3263))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) := c1_intro p3057 p3056 p3058 (node (node p3263 p3263) (node p3263 p3263))
                  rw [op_c1 hy475]
                  show (node p3056 p3056) = (node p3056 p3056)
                  rfl
                · by_cases hm476 : c4 v2 (node p3056 p3056)
                  · obtain ⟨p3351, p3352, p3353, ea476, eb476⟩ := c4_elim hm476
                    have e476_0 : (node (node p3056 (node p3352 p3352)) (node (node p3056 p3056) (node (node p3352 p3352) p3353))) = v2 := by grind
                    subst e476_0
                    have e476_1 : p3056 = p3351 := by grind
                    subst e476_1
                    rw [op_c4 hm425 hm442 hm459 hm476]
                    show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) (node p3352 p3352)))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                    have hn477 : ¬ c1 (node p3056 p3056) (node p3352 p3352) := by
                      intro h
                      obtain ⟨p3384, p3385, p3386, p3387, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn478 : ¬ c2 (node p3056 p3056) (node p3352 p3352) := by
                      intro h
                      obtain ⟨p3388, p3389, p3390, p3391, p3392, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn479 : ¬ c3 (node p3056 p3056) (node p3352 p3352) := by
                      intro h
                      obtain ⟨p3393, p3394, p3395, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn480 : ¬ c4 (node p3056 p3056) (node p3352 p3352) := by
                      intro h
                      obtain ⟨p3396, p3397, p3398, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn481 : ¬ c5 (node p3056 p3056) (node p3352 p3352) := by
                      intro h
                      obtain ⟨p3399, p3400, p3401, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn477 hn478 hn479 hn480 hn481]
                    show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                    have hn482 : ¬ c1 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)) := by
                      intro h
                      obtain ⟨p3402, p3403, p3404, p3405, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn483 : ¬ c2 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)) := by
                      intro h
                      obtain ⟨p3406, p3407, p3408, p3409, p3410, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn484 : ¬ c3 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)) := by
                      intro h
                      obtain ⟨p3411, p3412, p3413, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn485 : ¬ c4 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)) := by
                      intro h
                      obtain ⟨p3414, p3415, p3416, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn486 : ¬ c5 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)) := by
                      intro h
                      obtain ⟨p3417, p3418, p3419, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn482 hn483 hn484 hn485 hn486]
                    show (node p3056 p3056) = (op (op p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                    have hn487 : ¬ c1 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352))) := by
                      intro h
                      obtain ⟨p3420, p3421, p3422, p3423, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn488 : ¬ c2 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352))) := by
                      intro h
                      obtain ⟨p3424, p3425, p3426, p3427, p3428, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn489 : ¬ c3 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352))) := by
                      intro h
                      obtain ⟨p3429, p3430, p3431, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn490 : ¬ c4 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352))) := by
                      intro h
                      obtain ⟨p3432, p3433, p3434, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn491 : ¬ c5 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352))) := by
                      intro h
                      obtain ⟨p3435, p3436, p3437, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn487 hn488 hn489 hn490 hn491]
                    show (node p3056 p3056) = (op (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                    have hy492 : c1 (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node p3352 p3352)))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) := c1_intro p3057 p3056 p3058 (node p3352 p3352)
                    rw [op_c1 hy492]
                    show (node p3056 p3056) = (node p3056 p3056)
                    rfl
                  · by_cases hm493 : c5 v2 (node p3056 p3056)
                    · obtain ⟨p3442, p3443, p3444, ea493, eb493⟩ := c5_elim hm493
                      have e493_0 : (node (node p3056 p3443) (node (node p3056 p3056) (node p3443 (node p3444 p3443)))) = v2 := by grind
                      subst e493_0
                      have e493_1 : p3056 = p3442 := by grind
                      subst e493_1
                      rw [op_c5 hm425 hm442 hm459 hm476 hm493]
                      show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) p3443))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn494 : ¬ c1 (node p3056 p3056) p3443 := by
                        intro h
                        obtain ⟨p3478, p3479, p3480, p3481, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn495 : ¬ c2 (node p3056 p3056) p3443 := by
                        intro h
                        obtain ⟨p3482, p3483, p3484, p3485, p3486, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn496 : ¬ c3 (node p3056 p3056) p3443 := by
                        intro h
                        obtain ⟨p3487, p3488, p3489, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn497 : ¬ c4 (node p3056 p3056) p3443 := by
                        intro h
                        obtain ⟨p3490, p3491, p3492, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn498 : ¬ c5 (node p3056 p3056) p3443 := by
                        intro h
                        obtain ⟨p3493, p3494, p3495, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn494 hn495 hn496 hn497 hn498]
                      show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn499 : ¬ c1 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443) := by
                        intro h
                        obtain ⟨p3496, p3497, p3498, p3499, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn500 : ¬ c2 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443) := by
                        intro h
                        obtain ⟨p3500, p3501, p3502, p3503, p3504, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn501 : ¬ c3 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443) := by
                        intro h
                        obtain ⟨p3505, p3506, p3507, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn502 : ¬ c4 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443) := by
                        intro h
                        obtain ⟨p3508, p3509, p3510, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn503 : ¬ c5 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443) := by
                        intro h
                        obtain ⟨p3511, p3512, p3513, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn499 hn500 hn501 hn502 hn503]
                      show (node p3056 p3056) = (op (op p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn504 : ¬ c1 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443)) := by
                        intro h
                        obtain ⟨p3514, p3515, p3516, p3517, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn505 : ¬ c2 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443)) := by
                        intro h
                        obtain ⟨p3518, p3519, p3520, p3521, p3522, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn506 : ¬ c3 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443)) := by
                        intro h
                        obtain ⟨p3523, p3524, p3525, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn507 : ¬ c4 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443)) := by
                        intro h
                        obtain ⟨p3526, p3527, p3528, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn508 : ¬ c5 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443)) := by
                        intro h
                        obtain ⟨p3529, p3530, p3531, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn504 hn505 hn506 hn507 hn508]
                      show (node p3056 p3056) = (op (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hy509 : c1 (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) p3443))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) := c1_intro p3057 p3056 p3058 p3443
                      rw [op_c1 hy509]
                      show (node p3056 p3056) = (node p3056 p3056)
                      rfl
                    · rw [op_free hm425 hm442 hm459 hm476 hm493]
                      show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (op (node p3056 p3056) (node v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn510 : ¬ c1 (node p3056 p3056) (node v2 (node p3056 p3056)) := by
                        intro h
                        obtain ⟨p3536, p3537, p3538, p3539, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn511 : ¬ c2 (node p3056 p3056) (node v2 (node p3056 p3056)) := by
                        intro h
                        obtain ⟨p3540, p3541, p3542, p3543, p3544, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn512 : ¬ c3 (node p3056 p3056) (node v2 (node p3056 p3056)) := by
                        intro h
                        obtain ⟨p3545, p3546, p3547, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn513 : ¬ c4 (node p3056 p3056) (node v2 (node p3056 p3056)) := by
                        intro h
                        obtain ⟨p3548, p3549, p3550, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn514 : ¬ c5 (node p3056 p3056) (node v2 (node p3056 p3056)) := by
                        intro h
                        obtain ⟨p3551, p3552, p3553, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn510 hn511 hn512 hn513 hn514]
                      show (node p3056 p3056) = (op (op p3057 (op (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn515 : ¬ c1 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))) := by
                        intro h
                        obtain ⟨p3554, p3555, p3556, p3557, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn516 : ¬ c2 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))) := by
                        intro h
                        obtain ⟨p3558, p3559, p3560, p3561, p3562, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn517 : ¬ c3 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))) := by
                        intro h
                        obtain ⟨p3563, p3564, p3565, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn518 : ¬ c4 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))) := by
                        intro h
                        obtain ⟨p3566, p3567, p3568, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn519 : ¬ c5 (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))) := by
                        intro h
                        obtain ⟨p3569, p3570, p3571, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn515 hn516 hn517 hn518 hn519]
                      show (node p3056 p3056) = (op (op p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hn520 : ¬ c1 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056)))) := by
                        intro h
                        obtain ⟨p3572, p3573, p3574, p3575, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn521 : ¬ c2 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056)))) := by
                        intro h
                        obtain ⟨p3576, p3577, p3578, p3579, p3580, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn522 : ¬ c3 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056)))) := by
                        intro h
                        obtain ⟨p3581, p3582, p3583, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn523 : ¬ c4 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056)))) := by
                        intro h
                        obtain ⟨p3584, p3585, p3586, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn524 : ¬ c5 p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056)))) := by
                        intro h
                        obtain ⟨p3587, p3588, p3589, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn520 hn521 hn522 hn523 hn524]
                      show (node p3056 p3056) = (op (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))))
                      have hy525 : c1 (node p3057 (node (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) (node (node p3056 p3056) (node v2 (node p3056 p3056))))) (node (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057)))) (node (node p3056 p3057) (node (node p3056 p3056) (node p3057 (node p3058 p3057))))) := c1_intro p3057 p3056 p3058 (node v2 (node p3056 p3056))
                      rw [op_c1 hy525]
                      show (node p3056 p3056) = (node p3056 p3056)
                      rfl
          · rw [op_free hm1 hm97 hm193 hm306 hm419]
            show v0 = (op (op (node v1 v0) (op (op v1 v1) (op v0 (op v2 v0)))) (op v1 v1))
            have hn526 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p3594, p3595, p3596, p3597, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn527 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p3598, p3599, p3600, p3601, p3602, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn528 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p3603, p3604, p3605, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn529 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p3606, p3607, p3608, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn530 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p3609, p3610, p3611, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn526 hn527 hn528 hn529 hn530]
            show v0 = (op (op (node v1 v0) (op (node v1 v1) (op v0 (op v2 v0)))) (node v1 v1))
            by_cases hm531 : c1 v2 v0
            · obtain ⟨p3612, p3613, p3614, p3615, ea531, eb531⟩ := c1_elim hm531
              have e531_0 : (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = v0 := by grind
              subst e531_0
              have e531_1 : (node p3612 (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node (node p3613 p3613) p3615))) = v2 := by grind
              subst e531_1
              rw [op_c1 hm531]
              show (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = (op (op (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (op (node v1 v1) (op (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1))
              have hn532 : ¬ c1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613) := by
                intro h
                obtain ⟨p3638, p3639, p3640, p3641, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn533 : ¬ c2 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613) := by
                intro h
                obtain ⟨p3642, p3643, p3644, p3645, p3646, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn534 : ¬ c3 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613) := by
                intro h
                obtain ⟨p3647, p3648, p3649, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn535 : ¬ c4 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613) := by
                intro h
                obtain ⟨p3650, p3651, p3652, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn536 : ¬ c5 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613) := by
                intro h
                obtain ⟨p3653, p3654, p3655, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn532 hn533 hn534 hn535 hn536]
              show (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = (op (op (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (op (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1))
              have hn537 : ¬ c1 (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)) := by
                intro h
                obtain ⟨p3656, p3657, p3658, p3659, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn538 : ¬ c2 (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)) := by
                intro h
                obtain ⟨p3660, p3661, p3662, p3663, p3664, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn539 : ¬ c3 (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)) := by
                intro h
                obtain ⟨p3665, p3666, p3667, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn540 : ¬ c4 (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)) := by
                intro h
                obtain ⟨p3668, p3669, p3670, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn541 : ¬ c5 (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)) := by
                intro h
                obtain ⟨p3671, p3672, p3673, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn537 hn538 hn539 hn540 hn541]
              show (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = (op (op (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1))
              have hn542 : ¬ c1 (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613))) := by
                intro h
                obtain ⟨p3674, p3675, p3676, p3677, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn543 : ¬ c2 (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613))) := by
                intro h
                obtain ⟨p3678, p3679, p3680, p3681, p3682, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn544 : ¬ c3 (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613))) := by
                intro h
                obtain ⟨p3683, p3684, p3685, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn545 : ¬ c4 (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613))) := by
                intro h
                obtain ⟨p3686, p3687, p3688, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn546 : ¬ c5 (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613))) := by
                intro h
                obtain ⟨p3689, p3690, p3691, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn542 hn543 hn544 hn545 hn546]
              show (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = (op (node (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1))
              have hn547 : ¬ c1 (node (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1) := by
                intro h
                obtain ⟨p3692, p3693, p3694, p3695, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn548 : ¬ c2 (node (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1) := by
                intro h
                obtain ⟨p3696, p3697, p3698, p3699, p3700, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn549 : ¬ c3 (node (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1) := by
                intro h
                obtain ⟨p3701, p3702, p3703, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy550 : c4 (node (node v1 (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))) (node (node v1 v1) (node (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) (node p3613 p3613)))) (node v1 v1) := c4_intro v1 (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node p3613 p3613)
              rw [op_c4 hn547 hn548 hn549 hy550]
              show (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612))))) = (node (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))) (node (node p3613 p3612) (node (node p3613 p3613) (node p3612 (node p3614 p3612)))))
              rfl
            · by_cases hm551 : c2 v2 v0
              · obtain ⟨p3707, p3708, p3709, p3710, p3711, ea551, eb551⟩ := c2_elim hm551
                have e551_0 : (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = v0 := by grind
                subst e551_0
                have e551_1 : (node (node p3707 p3707) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node (node p3709 p3709) p3711))) = v2 := by grind
                subst e551_1
                rw [op_c2 hm531 hm551]
                show (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = (op (op (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (op (node v1 v1) (op (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1))
                have hn552 : ¬ c1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709) := by
                  intro h
                  obtain ⟨p3739, p3740, p3741, p3742, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn553 : ¬ c2 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709) := by
                  intro h
                  obtain ⟨p3743, p3744, p3745, p3746, p3747, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn554 : ¬ c3 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709) := by
                  intro h
                  obtain ⟨p3748, p3749, p3750, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn555 : ¬ c4 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709) := by
                  intro h
                  obtain ⟨p3751, p3752, p3753, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn556 : ¬ c5 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709) := by
                  intro h
                  obtain ⟨p3754, p3755, p3756, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn552 hn553 hn554 hn555 hn556]
                show (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = (op (op (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (op (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1))
                have hn557 : ¬ c1 (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)) := by
                  intro h
                  obtain ⟨p3757, p3758, p3759, p3760, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn558 : ¬ c2 (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)) := by
                  intro h
                  obtain ⟨p3761, p3762, p3763, p3764, p3765, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn559 : ¬ c3 (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)) := by
                  intro h
                  obtain ⟨p3766, p3767, p3768, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn560 : ¬ c4 (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)) := by
                  intro h
                  obtain ⟨p3769, p3770, p3771, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn561 : ¬ c5 (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)) := by
                  intro h
                  obtain ⟨p3772, p3773, p3774, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn557 hn558 hn559 hn560 hn561]
                show (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = (op (op (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1))
                have hn562 : ¬ c1 (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709))) := by
                  intro h
                  obtain ⟨p3775, p3776, p3777, p3778, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn563 : ¬ c2 (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709))) := by
                  intro h
                  obtain ⟨p3779, p3780, p3781, p3782, p3783, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn564 : ¬ c3 (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709))) := by
                  intro h
                  obtain ⟨p3784, p3785, p3786, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn565 : ¬ c4 (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709))) := by
                  intro h
                  obtain ⟨p3787, p3788, p3789, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn566 : ¬ c5 (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709))) := by
                  intro h
                  obtain ⟨p3790, p3791, p3792, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn562 hn563 hn564 hn565 hn566]
                show (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = (op (node (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1))
                have hn567 : ¬ c1 (node (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3793, p3794, p3795, p3796, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn568 : ¬ c2 (node (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3797, p3798, p3799, p3800, p3801, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn569 : ¬ c3 (node (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3802, p3803, p3804, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy570 : c4 (node (node v1 (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))) (node (node v1 v1) (node (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) (node p3709 p3709)))) (node v1 v1) := c4_intro v1 (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3709 p3709)
                rw [op_c4 hn567 hn568 hn569 hy570]
                show (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710)))) = (node (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))) (node p3708 (node (node p3709 p3709) (node (node p3707 p3707) p3710))))
                rfl
              · by_cases hm571 : c3 v2 v0
                · obtain ⟨p3808, p3809, p3810, ea571, eb571⟩ := c3_elim hm571
                  have e571_0 : (node p3809 p3809) = v0 := by grind
                  subst e571_0
                  have e571_1 : (node (node p3808 p3808) (node (node p3809 p3809) (node (node (node p3808 p3808) (node p3808 p3808)) p3810))) = v2 := by grind
                  subst e571_1
                  rw [op_c3 hm531 hm551 hm571]
                  show (node p3809 p3809) = (op (op (node v1 (node p3809 p3809)) (op (node v1 v1) (op (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1))
                  have hn572 : ¬ c1 (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)) := by
                    intro h
                    obtain ⟨p3841, p3842, p3843, p3844, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn573 : ¬ c2 (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)) := by
                    intro h
                    obtain ⟨p3845, p3846, p3847, p3848, p3849, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn574 : ¬ c3 (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)) := by
                    intro h
                    obtain ⟨p3850, p3851, p3852, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn575 : ¬ c4 (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)) := by
                    intro h
                    obtain ⟨p3853, p3854, p3855, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn576 : ¬ c5 (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)) := by
                    intro h
                    obtain ⟨p3856, p3857, p3858, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn572 hn573 hn574 hn575 hn576]
                  show (node p3809 p3809) = (op (op (node v1 (node p3809 p3809)) (op (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1))
                  have hn577 : ¬ c1 (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))) := by
                    intro h
                    obtain ⟨p3859, p3860, p3861, p3862, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn578 : ¬ c2 (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))) := by
                    intro h
                    obtain ⟨p3863, p3864, p3865, p3866, p3867, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn579 : ¬ c3 (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))) := by
                    intro h
                    obtain ⟨p3868, p3869, p3870, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn580 : ¬ c4 (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))) := by
                    intro h
                    obtain ⟨p3871, p3872, p3873, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn581 : ¬ c5 (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))) := by
                    intro h
                    obtain ⟨p3874, p3875, p3876, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn577 hn578 hn579 hn580 hn581]
                  show (node p3809 p3809) = (op (op (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1))
                  have hn582 : ¬ c1 (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)))) := by
                    intro h
                    obtain ⟨p3877, p3878, p3879, p3880, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn583 : ¬ c2 (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)))) := by
                    intro h
                    obtain ⟨p3881, p3882, p3883, p3884, p3885, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn584 : ¬ c3 (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)))) := by
                    intro h
                    obtain ⟨p3886, p3887, p3888, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn585 : ¬ c4 (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)))) := by
                    intro h
                    obtain ⟨p3889, p3890, p3891, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn586 : ¬ c5 (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808)))) := by
                    intro h
                    obtain ⟨p3892, p3893, p3894, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn582 hn583 hn584 hn585 hn586]
                  show (node p3809 p3809) = (op (node (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1))
                  have hn587 : ¬ c1 (node (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3895, p3896, p3897, p3898, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn588 : ¬ c2 (node (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3899, p3900, p3901, p3902, p3903, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn589 : ¬ c3 (node (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1) := by
                    intro h
                    obtain ⟨p3904, p3905, p3906, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy590 : c4 (node (node v1 (node p3809 p3809)) (node (node v1 v1) (node (node p3809 p3809) (node (node p3808 p3808) (node p3808 p3808))))) (node v1 v1) := c4_intro v1 p3809 (node (node p3808 p3808) (node p3808 p3808))
                  rw [op_c4 hn587 hn588 hn589 hy590]
                  show (node p3809 p3809) = (node p3809 p3809)
                  rfl
                · by_cases hm591 : c4 v2 v0
                  · obtain ⟨p3910, p3911, p3912, ea591, eb591⟩ := c4_elim hm591
                    have e591_0 : (node p3910 p3910) = v0 := by grind
                    subst e591_0
                    have e591_1 : (node (node p3910 (node p3911 p3911)) (node (node p3910 p3910) (node (node p3911 p3911) p3912))) = v2 := by grind
                    subst e591_1
                    rw [op_c4 hm531 hm551 hm571 hm591]
                    show (node p3910 p3910) = (op (op (node v1 (node p3910 p3910)) (op (node v1 v1) (op (node p3910 p3910) (node p3911 p3911)))) (node v1 v1))
                    have hn592 : ¬ c1 (node p3910 p3910) (node p3911 p3911) := by
                      intro h
                      obtain ⟨p3946, p3947, p3948, p3949, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn593 : ¬ c2 (node p3910 p3910) (node p3911 p3911) := by
                      intro h
                      obtain ⟨p3950, p3951, p3952, p3953, p3954, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn594 : ¬ c3 (node p3910 p3910) (node p3911 p3911) := by
                      intro h
                      obtain ⟨p3955, p3956, p3957, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn595 : ¬ c4 (node p3910 p3910) (node p3911 p3911) := by
                      intro h
                      obtain ⟨p3958, p3959, p3960, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn596 : ¬ c5 (node p3910 p3910) (node p3911 p3911) := by
                      intro h
                      obtain ⟨p3961, p3962, p3963, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn592 hn593 hn594 hn595 hn596]
                    show (node p3910 p3910) = (op (op (node v1 (node p3910 p3910)) (op (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1))
                    have hn597 : ¬ c1 (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)) := by
                      intro h
                      obtain ⟨p3964, p3965, p3966, p3967, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn598 : ¬ c2 (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)) := by
                      intro h
                      obtain ⟨p3968, p3969, p3970, p3971, p3972, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn599 : ¬ c3 (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)) := by
                      intro h
                      obtain ⟨p3973, p3974, p3975, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn600 : ¬ c4 (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)) := by
                      intro h
                      obtain ⟨p3976, p3977, p3978, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn601 : ¬ c5 (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)) := by
                      intro h
                      obtain ⟨p3979, p3980, p3981, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn597 hn598 hn599 hn600 hn601]
                    show (node p3910 p3910) = (op (op (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1))
                    have hn602 : ¬ c1 (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911))) := by
                      intro h
                      obtain ⟨p3982, p3983, p3984, p3985, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn603 : ¬ c2 (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911))) := by
                      intro h
                      obtain ⟨p3986, p3987, p3988, p3989, p3990, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn604 : ¬ c3 (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911))) := by
                      intro h
                      obtain ⟨p3991, p3992, p3993, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn605 : ¬ c4 (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911))) := by
                      intro h
                      obtain ⟨p3994, p3995, p3996, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn606 : ¬ c5 (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911))) := by
                      intro h
                      obtain ⟨p3997, p3998, p3999, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn602 hn603 hn604 hn605 hn606]
                    show (node p3910 p3910) = (op (node (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1))
                    have hn607 : ¬ c1 (node (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4000, p4001, p4002, p4003, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn608 : ¬ c2 (node (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4004, p4005, p4006, p4007, p4008, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn609 : ¬ c3 (node (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4009, p4010, p4011, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy610 : c4 (node (node v1 (node p3910 p3910)) (node (node v1 v1) (node (node p3910 p3910) (node p3911 p3911)))) (node v1 v1) := c4_intro v1 p3910 (node p3911 p3911)
                    rw [op_c4 hn607 hn608 hn609 hy610]
                    show (node p3910 p3910) = (node p3910 p3910)
                    rfl
                  · by_cases hm611 : c5 v2 v0
                    · obtain ⟨p4015, p4016, p4017, ea611, eb611⟩ := c5_elim hm611
                      have e611_0 : (node p4015 p4015) = v0 := by grind
                      subst e611_0
                      have e611_1 : (node (node p4015 p4016) (node (node p4015 p4015) (node p4016 (node p4017 p4016)))) = v2 := by grind
                      subst e611_1
                      rw [op_c5 hm531 hm551 hm571 hm591 hm611]
                      show (node p4015 p4015) = (op (op (node v1 (node p4015 p4015)) (op (node v1 v1) (op (node p4015 p4015) p4016))) (node v1 v1))
                      have hn612 : ¬ c1 (node p4015 p4015) p4016 := by
                        intro h
                        obtain ⟨p4054, p4055, p4056, p4057, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn613 : ¬ c2 (node p4015 p4015) p4016 := by
                        intro h
                        obtain ⟨p4058, p4059, p4060, p4061, p4062, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn614 : ¬ c3 (node p4015 p4015) p4016 := by
                        intro h
                        obtain ⟨p4063, p4064, p4065, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn615 : ¬ c4 (node p4015 p4015) p4016 := by
                        intro h
                        obtain ⟨p4066, p4067, p4068, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn616 : ¬ c5 (node p4015 p4015) p4016 := by
                        intro h
                        obtain ⟨p4069, p4070, p4071, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn612 hn613 hn614 hn615 hn616]
                      show (node p4015 p4015) = (op (op (node v1 (node p4015 p4015)) (op (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1))
                      have hn617 : ¬ c1 (node v1 v1) (node (node p4015 p4015) p4016) := by
                        intro h
                        obtain ⟨p4072, p4073, p4074, p4075, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn618 : ¬ c2 (node v1 v1) (node (node p4015 p4015) p4016) := by
                        intro h
                        obtain ⟨p4076, p4077, p4078, p4079, p4080, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn619 : ¬ c3 (node v1 v1) (node (node p4015 p4015) p4016) := by
                        intro h
                        obtain ⟨p4081, p4082, p4083, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn620 : ¬ c4 (node v1 v1) (node (node p4015 p4015) p4016) := by
                        intro h
                        obtain ⟨p4084, p4085, p4086, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn621 : ¬ c5 (node v1 v1) (node (node p4015 p4015) p4016) := by
                        intro h
                        obtain ⟨p4087, p4088, p4089, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn617 hn618 hn619 hn620 hn621]
                      show (node p4015 p4015) = (op (op (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1))
                      have hn622 : ¬ c1 (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016)) := by
                        intro h
                        obtain ⟨p4090, p4091, p4092, p4093, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn623 : ¬ c2 (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016)) := by
                        intro h
                        obtain ⟨p4094, p4095, p4096, p4097, p4098, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn624 : ¬ c3 (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016)) := by
                        intro h
                        obtain ⟨p4099, p4100, p4101, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn625 : ¬ c4 (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016)) := by
                        intro h
                        obtain ⟨p4102, p4103, p4104, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn626 : ¬ c5 (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016)) := by
                        intro h
                        obtain ⟨p4105, p4106, p4107, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn622 hn623 hn624 hn625 hn626]
                      show (node p4015 p4015) = (op (node (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1))
                      have hn627 : ¬ c1 (node (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4108, p4109, p4110, p4111, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn628 : ¬ c2 (node (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4112, p4113, p4114, p4115, p4116, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn629 : ¬ c3 (node (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4117, p4118, p4119, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy630 : c4 (node (node v1 (node p4015 p4015)) (node (node v1 v1) (node (node p4015 p4015) p4016))) (node v1 v1) := c4_intro v1 p4015 p4016
                      rw [op_c4 hn627 hn628 hn629 hy630]
                      show (node p4015 p4015) = (node p4015 p4015)
                      rfl
                    · rw [op_free hm531 hm551 hm571 hm591 hm611]
                      show v0 = (op (op (node v1 v0) (op (node v1 v1) (op v0 (node v2 v0)))) (node v1 v1))
                      have hn631 : ¬ c1 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4123, p4124, p4125, p4126, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn632 : ¬ c2 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4127, p4128, p4129, p4130, p4131, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn633 : ¬ c3 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4132, p4133, p4134, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn634 : ¬ c4 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4135, p4136, p4137, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn635 : ¬ c5 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4138, p4139, p4140, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn631 hn632 hn633 hn634 hn635]
                      show v0 = (op (op (node v1 v0) (op (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn636 : ¬ c1 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4141, p4142, p4143, p4144, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn637 : ¬ c2 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4145, p4146, p4147, p4148, p4149, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn638 : ¬ c3 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4150, p4151, p4152, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn639 : ¬ c4 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4153, p4154, p4155, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn640 : ¬ c5 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4156, p4157, p4158, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn636 hn637 hn638 hn639 hn640]
                      show v0 = (op (op (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn641 : ¬ c1 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4159, p4160, p4161, p4162, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn642 : ¬ c2 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4163, p4164, p4165, p4166, p4167, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn643 : ¬ c3 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4168, p4169, p4170, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn644 : ¬ c4 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4171, p4172, p4173, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn645 : ¬ c5 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4174, p4175, p4176, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn641 hn642 hn643 hn644 hn645]
                      show v0 = (op (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn646 : ¬ c1 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4177, p4178, p4179, p4180, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn647 : ¬ c2 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4181, p4182, p4183, p4184, p4185, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn648 : ¬ c3 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4186, p4187, p4188, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm649 : c4 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1)
                      · obtain ⟨p4189, p4190, p4191, ea649, eb649⟩ := c4_elim hm649
                        have e649_0 : (node p4190 p4190) = v0 := by grind
                        subst e649_0
                        have e649_1 : v1 = p4189 := by grind
                        subst e649_1
                        have e649_2 : (node v2 (node p4190 p4190)) = p4191 := by grind
                        subst e649_2
                        rw [op_c4 hn646 hn647 hn648 hm649]
                        show (node p4190 p4190) = (node p4190 p4190)
                        rfl
                      · have hy650 : c5 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := c5_intro v1 v0 v2
                        rw [op_c5 hn646 hn647 hn648 hm649 hy650]
                        show v0 = v0
                        rfl

end MDLab.TermModel.A08c87946d8

#print axioms MDLab.TermModel.A08c87946d8.law
