/-!
# A term model for  x = ((y*x)*((y*y)*(x*(z*x))))*(y*y)  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ac8ad5fb97a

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

/-- rule 1:  (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) * (node X1 X1)  ->  (node (node X0 X0) (node X0 X0)) -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (l (l (r a))) (l (l (r a)))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (r a)))))) ∧ b = (node (l (l (r a))) (l (l (r a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) ∧ b = (node X1 X1) :=
  ⟨(l (l a)), (l (l (r a))), (r (r (r a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) * (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))  ->  (node X1 X1) -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (r (r a)))))) ∧ b = (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) ∧ b = (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) :=
  ⟨(l a), (l (l (l (l (r a))))), (l (r (r (r (l (l (r a))))))), (r (r (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) * (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3))))  ->  (node X2 X2) -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a)))))))))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (r (r (r a)))))) ∧ b = (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) ∧ b = (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) :=
  ⟨(l (l a)), (l (l (l (r a)))), (l (l (r (l (l (r a)))))), (r (r (r (l (l (r a)))))), (r (r (r a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 : Tr) : c3 (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) := by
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

def op (a b : Tr) : Tr := if c1 a b then (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) else if c2 a b then (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) else if c3 a b then (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) else if c4 a b then (node (l (r (l a))) (l (r (l a)))) else if c5 a b then (r (l a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (l (r (l a))) (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 v0) (op (op v1 v1) (op v0 (op v2 v0)))) (op v1 v1)) := by
  by_cases hm1 : c1 v1 v0
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1001 p1001) = v0 := by grind
    subst e1_0
    have e1_1 : (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) = v1 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (op (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) (op v2 (node p1001 p1001))))) (op (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
    have hn2 : ¬ c1 (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) := by
      intro h
      obtain ⟨p1009, p1010, p1011, p1012, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) := by
      intro h
      obtain ⟨p1013, p1014, p1015, p1016, p1017, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c4 (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) := by
      intro h
      obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c5 (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) := by
      intro h
      obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4 hn5 hn6]
    show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) (op v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
    by_cases hm7 : c1 v2 (node p1001 p1001)
    · obtain ⟨p1024, p1025, p1026, ea7, eb7⟩ := c1_elim hm7
      have e7_0 : (node (node p1024 p1024) (node (node p1001 p1001) (node (node (node p1024 p1024) (node p1024 p1024)) p1026))) = v2 := by grind
      subst e7_0
      have e7_1 : p1001 = p1025 := by grind
      subst e7_1
      rw [op_c1 hm7]
      show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
      have hn8 : ¬ c1 (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)) := by
        intro h
        obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c2 (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)) := by
        intro h
        obtain ⟨p1033, p1034, p1035, p1036, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c3 (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)) := by
        intro h
        obtain ⟨p1037, p1038, p1039, p1040, p1041, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c4 (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c5 (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn8 hn9 hn10 hn11 hn12]
      show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
      have hn13 : ¬ c1 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))) := by
        intro h
        obtain ⟨p1051, p1052, p1053, p1054, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, p1059, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))) := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
      have hn18 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)))) := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)))) := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)))) := by
        intro h
        obtain ⟨p1073, p1074, p1075, p1076, p1077, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)))) := by
        intro h
        obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024)))) := by
        intro h
        obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show (node p1001 p1001) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
      by_cases hm23 : c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))))
      · obtain ⟨p1084, p1085, p1086, ea23, eb23⟩ := c1_elim hm23
        have e23_0 : (node (node p1000 p1000) (node p1000 p1000)) = p1001 := by grind
        subst e23_0
        have e23_1 : (node p1000 p1000) = p1084 := by grind
        subst e23_1
        have e23_2 : (node (node p1000 p1000) (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) = p1085 := by grind
        subst e23_2
        have e23_3 : (node (node p1024 p1024) (node p1024 p1024)) = p1086 := by grind
        subst e23_3
        rw [op_c1 hm23]
        show (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) = (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))
        rfl
      · have hn24 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
          intro h
          obtain ⟨p1090, p1091, p1092, p1093, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy25 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node (node p1024 p1024) (node p1024 p1024))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) p1001 p1002 (node (node p1024 p1024) (node p1024 p1024))
        rw [op_c3 hm23 hn24 hy25]
        show (node p1001 p1001) = (node p1001 p1001)
        rfl
    · by_cases hm26 : c2 v2 (node p1001 p1001)
      · obtain ⟨p1099, p1100, p1101, p1102, ea26, eb26⟩ := c2_elim hm26
        have e26_0 : (node p1099 (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node p1100 p1100) p1102))) = v2 := by grind
        subst e26_0
        have e26_1 : (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) = p1001 := by grind
        subst e26_1
        rw [op_c2 hm7 hm26]
        show (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
        have hn27 : ¬ c1 (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100) := by
          intro h
          obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c2 (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100) := by
          intro h
          obtain ⟨p1113, p1114, p1115, p1116, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c3 (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100) := by
          intro h
          obtain ⟨p1117, p1118, p1119, p1120, p1121, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c4 (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100) := by
          intro h
          obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c5 (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100) := by
          intro h
          obtain ⟨p1125, p1126, p1127, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn27 hn28 hn29 hn30 hn31]
        show (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
        have hn32 : ¬ c1 (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)) := by
          intro h
          obtain ⟨p1128, p1129, p1130, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)) := by
          intro h
          obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)) := by
          intro h
          obtain ⟨p1135, p1136, p1137, p1138, p1139, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)) := by
          intro h
          obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c5 (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35 hn36]
        show (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
        have hn37 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100))) := by
          intro h
          obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100))) := by
          intro h
          obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100))) := by
          intro h
          obtain ⟨p1153, p1154, p1155, p1156, p1157, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100))) := by
          intro h
          obtain ⟨p1158, p1159, p1160, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100))) := by
          intro h
          obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn37 hn38 hn39 hn40 hn41]
        show (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
        have hn42 : ¬ c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
          intro h
          obtain ⟨p1164, p1165, p1166, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
          intro h
          obtain ⟨p1167, p1168, p1169, p1170, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy44 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node p1100 p1100)))) (node (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) p1002 (node p1100 p1100)
        rw [op_c3 hn42 hn43 hy44]
        show (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099))))) = (node (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))) (node (node p1100 p1099) (node (node p1100 p1100) (node p1099 (node p1101 p1099)))))
        rfl
      · by_cases hm45 : c3 v2 (node p1001 p1001)
        · obtain ⟨p1176, p1177, p1178, p1179, p1180, ea45, eb45⟩ := c3_elim hm45
          have e45_0 : (node (node p1176 p1176) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node p1178 p1178) p1180))) = v2 := by grind
          subst e45_0
          have e45_1 : (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) = p1001 := by grind
          subst e45_1
          rw [op_c3 hm7 hm26 hm45]
          show (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
          have hn46 : ¬ c1 (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178) := by
            intro h
            obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c2 (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178) := by
            intro h
            obtain ⟨p1196, p1197, p1198, p1199, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c3 (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178) := by
            intro h
            obtain ⟨p1200, p1201, p1202, p1203, p1204, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn49 : ¬ c4 (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178) := by
            intro h
            obtain ⟨p1205, p1206, p1207, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c5 (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178) := by
            intro h
            obtain ⟨p1208, p1209, p1210, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn46 hn47 hn48 hn49 hn50]
          show (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
          have hn51 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)) := by
            intro h
            obtain ⟨p1211, p1212, p1213, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)) := by
            intro h
            obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn53 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)) := by
            intro h
            obtain ⟨p1218, p1219, p1220, p1221, p1222, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c4 (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)) := by
            intro h
            obtain ⟨p1223, p1224, p1225, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c5 (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)) := by
            intro h
            obtain ⟨p1226, p1227, p1228, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn51 hn52 hn53 hn54 hn55]
          show (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
          have hn56 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178))) := by
            intro h
            obtain ⟨p1229, p1230, p1231, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn57 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178))) := by
            intro h
            obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn58 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178))) := by
            intro h
            obtain ⟨p1236, p1237, p1238, p1239, p1240, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178))) := by
            intro h
            obtain ⟨p1241, p1242, p1243, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn60 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178))) := by
            intro h
            obtain ⟨p1244, p1245, p1246, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn56 hn57 hn58 hn59 hn60]
          show (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
          have hn61 : ¬ c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
            intro h
            obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro p1176 (node (node (node (node p1176 p1176) (node p1176 p1176)) (node (node p1176 p1176) (node p1176 p1176))) (node (node (node p1176 p1176) (node p1176 p1176)) (node (node p1176 p1176) (node p1176 p1176)))) p1180
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
            intro h
            obtain ⟨p1253, p1254, p1255, p1256, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy63 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node p1178 p1178)))) (node (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) p1002 (node p1178 p1178)
          rw [op_c3 hn61 hn62 hy63]
          show (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179)))) = (node (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))) (node p1177 (node (node p1178 p1178) (node (node p1176 p1176) p1179))))
          rfl
        · by_cases hm64 : c4 v2 (node p1001 p1001)
          · obtain ⟨p1262, p1263, p1264, ea64, eb64⟩ := c4_elim hm64
            have e64_0 : (node (node p1001 (node p1263 p1263)) (node (node p1001 p1001) (node (node p1263 p1263) p1264))) = v2 := by grind
            subst e64_0
            have e64_1 : p1001 = p1262 := by grind
            subst e64_1
            rw [op_c4 hm7 hm26 hm45 hm64]
            show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
            have hn65 : ¬ c1 (node p1001 p1001) (node p1263 p1263) := by
              intro h
              obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn66 : ¬ c2 (node p1001 p1001) (node p1263 p1263) := by
              intro h
              obtain ⟨p1283, p1284, p1285, p1286, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn67 : ¬ c3 (node p1001 p1001) (node p1263 p1263) := by
              intro h
              obtain ⟨p1287, p1288, p1289, p1290, p1291, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn68 : ¬ c4 (node p1001 p1001) (node p1263 p1263) := by
              intro h
              obtain ⟨p1292, p1293, p1294, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c5 (node p1001 p1001) (node p1263 p1263) := by
              intro h
              obtain ⟨p1295, p1296, p1297, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn65 hn66 hn67 hn68 hn69]
            show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
            have hn70 : ¬ c1 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)) := by
              intro h
              obtain ⟨p1298, p1299, p1300, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c2 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)) := by
              intro h
              obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c3 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)) := by
              intro h
              obtain ⟨p1305, p1306, p1307, p1308, p1309, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn73 : ¬ c4 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)) := by
              intro h
              obtain ⟨p1310, p1311, p1312, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn74 : ¬ c5 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)) := by
              intro h
              obtain ⟨p1313, p1314, p1315, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn70 hn71 hn72 hn73 hn74]
            show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
            have hn75 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263))) := by
              intro h
              obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263))) := by
              intro h
              obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263))) := by
              intro h
              obtain ⟨p1323, p1324, p1325, p1326, p1327, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263))) := by
              intro h
              obtain ⟨p1328, p1329, p1330, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263))) := by
              intro h
              obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn75 hn76 hn77 hn78 hn79]
            show (node p1001 p1001) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
            by_cases hm80 : c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))))
            · obtain ⟨p1334, p1335, p1336, ea80, eb80⟩ := c1_elim hm80
              have e80_0 : (node (node p1000 p1000) (node p1000 p1000)) = p1001 := by grind
              subst e80_0
              have e80_1 : (node p1000 p1000) = p1334 := by grind
              subst e80_1
              have e80_2 : (node (node p1000 p1000) (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) = p1335 := by grind
              subst e80_2
              have e80_3 : (node p1263 p1263) = p1336 := by grind
              subst e80_3
              rw [op_c1 hm80]
              show (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) = (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))
              rfl
            · have hn81 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
                intro h
                obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy82 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node p1263 p1263)))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) p1001 p1002 (node p1263 p1263)
              rw [op_c3 hm80 hn81 hy82]
              show (node p1001 p1001) = (node p1001 p1001)
              rfl
          · by_cases hm83 : c5 v2 (node p1001 p1001)
            · obtain ⟨p1361, p1362, p1363, ea83, eb83⟩ := c5_elim hm83
              have e83_0 : (node (node p1001 p1362) (node (node p1001 p1001) (node p1362 (node p1363 p1362)))) = v2 := by grind
              subst e83_0
              have e83_1 : p1001 = p1361 := by grind
              subst e83_1
              rw [op_c5 hm7 hm26 hm45 hm64 hm83]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn84 : ¬ c1 (node p1001 p1001) p1362 := by
                intro h
                obtain ⟨p1382, p1383, p1384, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn85 : ¬ c2 (node p1001 p1001) p1362 := by
                intro h
                obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn86 : ¬ c3 (node p1001 p1001) p1362 := by
                intro h
                obtain ⟨p1389, p1390, p1391, p1392, p1393, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn87 : ¬ c4 (node p1001 p1001) p1362 := by
                intro h
                obtain ⟨p1394, p1395, p1396, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn88 : ¬ c5 (node p1001 p1001) p1362 := by
                intro h
                obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn84 hn85 hn86 hn87 hn88]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn89 : ¬ c1 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362) := by
                intro h
                obtain ⟨p1400, p1401, p1402, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn90 : ¬ c2 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362) := by
                intro h
                obtain ⟨p1403, p1404, p1405, p1406, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn91 : ¬ c3 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362) := by
                intro h
                obtain ⟨p1407, p1408, p1409, p1410, p1411, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn92 : ¬ c4 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362) := by
                intro h
                obtain ⟨p1412, p1413, p1414, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn93 : ¬ c5 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362) := by
                intro h
                obtain ⟨p1415, p1416, p1417, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn89 hn90 hn91 hn92 hn93]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn94 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362)) := by
                intro h
                obtain ⟨p1418, p1419, p1420, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn95 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362)) := by
                intro h
                obtain ⟨p1421, p1422, p1423, p1424, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn96 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362)) := by
                intro h
                obtain ⟨p1425, p1426, p1427, p1428, p1429, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn97 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362)) := by
                intro h
                obtain ⟨p1430, p1431, p1432, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn98 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362)) := by
                intro h
                obtain ⟨p1433, p1434, p1435, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn94 hn95 hn96 hn97 hn98]
              show (node p1001 p1001) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              by_cases hm99 : c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))))
              · obtain ⟨p1436, p1437, p1438, ea99, eb99⟩ := c1_elim hm99
                have e99_0 : (node (node p1000 p1000) (node p1000 p1000)) = p1001 := by grind
                subst e99_0
                have e99_1 : (node p1000 p1000) = p1436 := by grind
                subst e99_1
                have e99_2 : (node (node p1000 p1000) (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) = p1437 := by grind
                subst e99_2
                have e99_3 : p1362 = p1438 := by grind
                subst e99_3
                rw [op_c1 hm99]
                show (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) = (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))
                rfl
              · have hn100 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
                  intro h
                  obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy101 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) p1362))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) p1001 p1002 p1362
                rw [op_c3 hm99 hn100 hy101]
                show (node p1001 p1001) = (node p1001 p1001)
                rfl
            · rw [op_free hm7 hm26 hm45 hm64 hm83]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (op (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn102 : ¬ c1 (node p1001 p1001) (node v2 (node p1001 p1001)) := by
                intro h
                obtain ⟨p1466, p1467, p1468, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn103 : ¬ c2 (node p1001 p1001) (node v2 (node p1001 p1001)) := by
                intro h
                obtain ⟨p1469, p1470, p1471, p1472, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn104 : ¬ c3 (node p1001 p1001) (node v2 (node p1001 p1001)) := by
                intro h
                obtain ⟨p1473, p1474, p1475, p1476, p1477, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn105 : ¬ c4 (node p1001 p1001) (node v2 (node p1001 p1001)) := by
                intro h
                obtain ⟨p1478, p1479, p1480, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn106 : ¬ c5 (node p1001 p1001) (node v2 (node p1001 p1001)) := by
                intro h
                obtain ⟨p1481, p1482, p1483, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn102 hn103 hn104 hn105 hn106]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (op (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn107 : ¬ c1 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))) := by
                intro h
                obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn108 : ¬ c2 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))) := by
                intro h
                obtain ⟨p1487, p1488, p1489, p1490, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn109 : ¬ c3 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))) := by
                intro h
                obtain ⟨p1491, p1492, p1493, p1494, p1495, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn110 : ¬ c4 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))) := by
                intro h
                obtain ⟨p1496, p1497, p1498, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c5 (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))) := by
                intro h
                obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn107 hn108 hn109 hn110 hn111]
              show (node p1001 p1001) = (op (op (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              have hn112 : ¬ c1 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001)))) := by
                intro h
                obtain ⟨p1502, p1503, p1504, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c2 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001)))) := by
                intro h
                obtain ⟨p1505, p1506, p1507, p1508, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c3 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001)))) := by
                intro h
                obtain ⟨p1509, p1510, p1511, p1512, p1513, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c4 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001)))) := by
                intro h
                obtain ⟨p1514, p1515, p1516, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn116 : ¬ c5 (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001)))) := by
                intro h
                obtain ⟨p1517, p1518, p1519, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn112 hn113 hn114 hn115 hn116]
              show (node p1001 p1001) = (op (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))))
              by_cases hm117 : c1 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))))
              · obtain ⟨p1520, p1521, p1522, ea117, eb117⟩ := c1_elim hm117
                have e117_0 : (node (node p1000 p1000) (node p1000 p1000)) = p1001 := by grind
                subst e117_0
                have e117_1 : (node p1000 p1000) = p1520 := by grind
                subst e117_1
                have e117_2 : (node (node p1000 p1000) (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) = p1521 := by grind
                subst e117_2
                have e117_3 : (node v2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))) = p1522 := by grind
                subst e117_3
                rw [op_c1 hm117]
                show (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) = (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))
                rfl
              · have hn118 : ¬ c2 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := by
                  intro h
                  obtain ⟨p1544, p1545, p1546, p1547, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy119 : c3 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) (node (node p1001 p1001) (node v2 (node p1001 p1001))))) (node (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002))) (node (node p1000 p1000) (node (node p1001 p1001) (node (node (node p1000 p1000) (node p1000 p1000)) p1002)))) := c3_intro (node p1000 p1000) (node p1000 p1000) p1001 p1002 (node v2 (node p1001 p1001))
                rw [op_c3 hm117 hn118 hy119]
                show (node p1001 p1001) = (node p1001 p1001)
                rfl
  · by_cases hm120 : c2 v1 v0
    · obtain ⟨p1553, p1554, p1555, p1556, ea120, eb120⟩ := c2_elim hm120
      have e120_0 : (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = v0 := by grind
      subst e120_0
      have e120_1 : (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) = v1 := by grind
      subst e120_1
      rw [op_c2 hm1 hm120]
      show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (op (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (op v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (op (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
      have hn121 : ¬ c1 (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) := by
        intro h
        obtain ⟨p1564, p1565, p1566, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn122 : ¬ c2 (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) := by
        intro h
        obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn123 : ¬ c3 (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) := by
        intro h
        obtain ⟨p1571, p1572, p1573, p1574, p1575, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn124 : ¬ c4 (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) := by
        intro h
        obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn125 : ¬ c5 (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) := by
        intro h
        obtain ⟨p1579, p1580, p1581, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn121 hn122 hn123 hn124 hn125]
      show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (op v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
      by_cases hm126 : c1 v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
      · obtain ⟨p1582, p1583, p1584, ea126, eb126⟩ := c1_elim hm126
        have e126_0 : (node (node p1582 p1582) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node (node p1582 p1582) (node p1582 p1582)) p1584))) = v2 := by grind
        subst e126_0
        have e126_1 : (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) = p1583 := by grind
        subst e126_1
        rw [op_c1 hm126]
        show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
        have hn127 : ¬ c1 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)) := by
          intro h
          obtain ⟨p1591, p1592, p1593, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn128 : ¬ c2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)) := by
          intro h
          obtain ⟨p1594, p1595, p1596, p1597, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn129 : ¬ c3 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)) := by
          intro h
          obtain ⟨p1598, p1599, p1600, p1601, p1602, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn130 : ¬ c4 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)) := by
          intro h
          obtain ⟨p1603, p1604, p1605, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn131 : ¬ c5 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)) := by
          intro h
          obtain ⟨p1606, p1607, p1608, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn127 hn128 hn129 hn130 hn131]
        show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
        have hn132 : ¬ c1 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))) := by
          intro h
          obtain ⟨p1609, p1610, p1611, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn133 : ¬ c2 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))) := by
          intro h
          obtain ⟨p1612, p1613, p1614, p1615, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn134 : ¬ c3 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))) := by
          intro h
          obtain ⟨p1616, p1617, p1618, p1619, p1620, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn135 : ¬ c4 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))) := by
          intro h
          obtain ⟨p1621, p1622, p1623, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn136 : ¬ c5 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))) := by
          intro h
          obtain ⟨p1624, p1625, p1626, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn132 hn133 hn134 hn135 hn136]
        show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
        have hn137 : ¬ c1 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)))) := by
          intro h
          obtain ⟨p1627, p1628, p1629, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn138 : ¬ c2 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)))) := by
          intro h
          obtain ⟨p1630, p1631, p1632, p1633, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn139 : ¬ c3 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)))) := by
          intro h
          obtain ⟨p1634, p1635, p1636, p1637, p1638, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn140 : ¬ c4 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)))) := by
          intro h
          obtain ⟨p1639, p1640, p1641, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn141 : ¬ c5 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582)))) := by
          intro h
          obtain ⟨p1642, p1643, p1644, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn137 hn138 hn139 hn140 hn141]
        show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
        have hn142 : ¬ c1 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
          intro h
          obtain ⟨p1645, p1646, p1647, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn143 : ¬ c2 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
          intro h
          obtain ⟨p1648, p1649, p1650, p1651, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy144 : c3 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1582 p1582) (node p1582 p1582))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := c3_intro p1554 p1553 (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1556 (node (node p1582 p1582) (node p1582 p1582))
        rw [op_c3 hn142 hn143 hy144]
        show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
        rfl
      · by_cases hm145 : c2 v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
        · obtain ⟨p1657, p1658, p1659, p1660, ea145, eb145⟩ := c2_elim hm145
          have e145_0 : (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1660))) = v2 := by grind
          subst e145_0
          have e145_1 : p1553 = p1657 := by grind
          subst e145_1
          have e145_2 : p1554 = p1658 := by grind
          subst e145_2
          have e145_3 : p1555 = p1659 := by grind
          subst e145_3
          rw [op_c2 hm126 hm145]
          show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
          have hn146 : ¬ c1 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554) := by
            intro h
            obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554) := by
            intro h
            obtain ⟨p1674, p1675, p1676, p1677, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn148 : ¬ c3 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554) := by
            intro h
            obtain ⟨p1678, p1679, p1680, p1681, p1682, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn149 : ¬ c4 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554) := by
            intro h
            obtain ⟨p1683, p1684, p1685, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn150 : ¬ c5 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554) := by
            intro h
            obtain ⟨p1686, p1687, p1688, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn146 hn147 hn148 hn149 hn150]
          show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
          have hn151 : ¬ c1 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)) := by
            intro h
            obtain ⟨p1689, p1690, p1691, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c2 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)) := by
            intro h
            obtain ⟨p1692, p1693, p1694, p1695, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn153 : ¬ c3 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)) := by
            intro h
            obtain ⟨p1696, p1697, p1698, p1699, p1700, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c4 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)) := by
            intro h
            obtain ⟨p1701, p1702, p1703, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c5 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)) := by
            intro h
            obtain ⟨p1704, p1705, p1706, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn151 hn152 hn153 hn154 hn155]
          show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
          have hn156 : ¬ c1 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554))) := by
            intro h
            obtain ⟨p1707, p1708, p1709, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn157 : ¬ c2 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554))) := by
            intro h
            obtain ⟨p1710, p1711, p1712, p1713, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c3 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554))) := by
            intro h
            obtain ⟨p1714, p1715, p1716, p1717, p1718, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c4 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554))) := by
            intro h
            obtain ⟨p1719, p1720, p1721, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c5 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554))) := by
            intro h
            obtain ⟨p1722, p1723, p1724, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn156 hn157 hn158 hn159 hn160]
          show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
          have hn161 : ¬ c1 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
            intro h
            obtain ⟨p1725, p1726, p1727, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c2 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
            intro h
            obtain ⟨p1728, p1729, p1730, p1731, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy163 : c3 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1554 p1554)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := c3_intro p1554 p1553 (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1556 (node p1554 p1554)
          rw [op_c3 hn161 hn162 hy163]
          show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
          rfl
        · have hn164 : ¬ c3 v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) := by
            intro h
            obtain ⟨p1737, p1738, p1739, p1740, p1741, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node p1737 p1737) p1554 p1555 p1741
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm165 : c4 v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
          · obtain ⟨p1752, p1753, p1754, ea165, eb165⟩ := c4_elim hm165
            have e165_0 : (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node p1753 p1753)) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1753 p1753) p1754))) = v2 := by grind
            subst e165_0
            have e165_1 : (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) = p1752 := by grind
            subst e165_1
            rw [op_c4 hm126 hm145 hn164 hm165]
            show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
            have hn166 : ¬ c1 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753) := by
              intro h
              obtain ⟨p1768, p1769, p1770, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753) := by
              intro h
              obtain ⟨p1771, p1772, p1773, p1774, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c3 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753) := by
              intro h
              obtain ⟨p1775, p1776, p1777, p1778, p1779, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c4 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753) := by
              intro h
              obtain ⟨p1780, p1781, p1782, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c5 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753) := by
              intro h
              obtain ⟨p1783, p1784, p1785, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn166 hn167 hn168 hn169 hn170]
            show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
            have hn171 : ¬ c1 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)) := by
              intro h
              obtain ⟨p1786, p1787, p1788, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn172 : ¬ c2 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)) := by
              intro h
              obtain ⟨p1789, p1790, p1791, p1792, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c3 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)) := by
              intro h
              obtain ⟨p1793, p1794, p1795, p1796, p1797, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c4 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)) := by
              intro h
              obtain ⟨p1798, p1799, p1800, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c5 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)) := by
              intro h
              obtain ⟨p1801, p1802, p1803, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn171 hn172 hn173 hn174 hn175]
            show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
            have hn176 : ¬ c1 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753))) := by
              intro h
              obtain ⟨p1804, p1805, p1806, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753))) := by
              intro h
              obtain ⟨p1807, p1808, p1809, p1810, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753))) := by
              intro h
              obtain ⟨p1811, p1812, p1813, p1814, p1815, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753))) := by
              intro h
              obtain ⟨p1816, p1817, p1818, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c5 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753))) := by
              intro h
              obtain ⟨p1819, p1820, p1821, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179 hn180]
            show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
            have hn181 : ¬ c1 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
              intro h
              obtain ⟨p1822, p1823, p1824, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c2 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
              intro h
              obtain ⟨p1825, p1826, p1827, p1828, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy183 : c3 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1753 p1753)))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := c3_intro p1554 p1553 (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1556 (node p1753 p1753)
            rw [op_c3 hn181 hn182 hy183]
            show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
            rfl
          · by_cases hm184 : c5 v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
            · obtain ⟨p1834, p1835, p1836, ea184, eb184⟩ := c5_elim hm184
              have e184_0 : (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1835) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node p1835 (node p1836 p1835)))) = v2 := by grind
              subst e184_0
              have e184_1 : (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) = p1834 := by grind
              subst e184_1
              rw [op_c5 hm126 hm145 hn164 hm165 hm184]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn185 : ¬ c1 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835 := by
                intro h
                obtain ⟨p1853, p1854, p1855, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835 := by
                intro h
                obtain ⟨p1856, p1857, p1858, p1859, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c3 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835 := by
                intro h
                obtain ⟨p1860, p1861, p1862, p1863, p1864, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c4 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835 := by
                intro h
                obtain ⟨p1865, p1866, p1867, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c5 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835 := by
                intro h
                obtain ⟨p1868, p1869, p1870, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn185 hn186 hn187 hn188 hn189]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn190 : ¬ c1 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835) := by
                intro h
                obtain ⟨p1871, p1872, p1873, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn191 : ¬ c2 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835) := by
                intro h
                obtain ⟨p1874, p1875, p1876, p1877, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn192 : ¬ c3 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835) := by
                intro h
                obtain ⟨p1878, p1879, p1880, p1881, p1882, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c4 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835) := by
                intro h
                obtain ⟨p1883, p1884, p1885, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c5 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835) := by
                intro h
                obtain ⟨p1886, p1887, p1888, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn190 hn191 hn192 hn193 hn194]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn195 : ¬ c1 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835)) := by
                intro h
                obtain ⟨p1889, p1890, p1891, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn196 : ¬ c2 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835)) := by
                intro h
                obtain ⟨p1892, p1893, p1894, p1895, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn197 : ¬ c3 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835)) := by
                intro h
                obtain ⟨p1896, p1897, p1898, p1899, p1900, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn198 : ¬ c4 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835)) := by
                intro h
                obtain ⟨p1901, p1902, p1903, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn199 : ¬ c5 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835)) := by
                intro h
                obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn195 hn196 hn197 hn198 hn199]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn200 : ¬ c1 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
                intro h
                obtain ⟨p1907, p1908, p1909, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn201 : ¬ c2 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
                intro h
                obtain ⟨p1910, p1911, p1912, p1913, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy202 : c3 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) p1835))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := c3_intro p1554 p1553 (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1556 p1835
              rw [op_c3 hn200 hn201 hy202]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
              rfl
            · rw [op_free hm126 hm145 hn164 hm165 hm184]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (op (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn203 : ¬ c1 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))) := by
                intro h
                obtain ⟨p1919, p1920, p1921, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn204 : ¬ c2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))) := by
                intro h
                obtain ⟨p1922, p1923, p1924, p1925, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn205 : ¬ c3 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))) := by
                intro h
                obtain ⟨p1926, p1927, p1928, p1929, p1930, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c4 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))) := by
                intro h
                obtain ⟨p1931, p1932, p1933, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn207 : ¬ c5 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))) := by
                intro h
                obtain ⟨p1934, p1935, p1936, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn203 hn204 hn205 hn206 hn207]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (op (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn208 : ¬ c1 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))) := by
                intro h
                obtain ⟨p1937, p1938, p1939, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn209 : ¬ c2 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))) := by
                intro h
                obtain ⟨p1940, p1941, p1942, p1943, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn210 : ¬ c3 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))) := by
                intro h
                obtain ⟨p1944, p1945, p1946, p1947, p1948, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c4 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))) := by
                intro h
                obtain ⟨p1949, p1950, p1951, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c5 (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))) := by
                intro h
                obtain ⟨p1952, p1953, p1954, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn208 hn209 hn210 hn211 hn212]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (op (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn213 : ¬ c1 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))))) := by
                intro h
                obtain ⟨p1955, p1956, p1957, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn214 : ¬ c2 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))))) := by
                intro h
                obtain ⟨p1958, p1959, p1960, p1961, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn215 : ¬ c3 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))))) := by
                intro h
                obtain ⟨p1962, p1963, p1964, p1965, p1966, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn216 : ¬ c4 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))))) := by
                intro h
                obtain ⟨p1967, p1968, p1969, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn217 : ¬ c5 (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))))) := by
                intro h
                obtain ⟨p1970, p1971, p1972, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn213 hn214 hn215 hn216 hn217]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (op (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))))
              have hn218 : ¬ c1 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
                intro h
                obtain ⟨p1973, p1974, p1975, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn219 : ¬ c2 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := by
                intro h
                obtain ⟨p1976, p1977, p1978, p1979, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy220 : c3 (node (node p1554 p1554) (node (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))))) (node (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556))) (node p1553 (node (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) (node (node p1554 p1554) p1556)))) := c3_intro p1554 p1553 (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) p1556 (node v2 (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))))
              rw [op_c3 hn218 hn219 hy220]
              show (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553))))) = (node (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))) (node (node p1554 p1553) (node (node p1554 p1554) (node p1553 (node p1555 p1553)))))
              rfl
    · by_cases hm221 : c3 v1 v0
      · obtain ⟨p1985, p1986, p1987, p1988, p1989, ea221, eb221⟩ := c3_elim hm221
        have e221_0 : (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = v0 := by grind
        subst e221_0
        have e221_1 : (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) = v1 := by grind
        subst e221_1
        rw [op_c3 hm1 hm120 hm221]
        show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (op (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (op v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (op (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
        have hn222 : ¬ c1 (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) := by
          intro h
          obtain ⟨p2002, p2003, p2004, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn223 : ¬ c2 (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) := by
          intro h
          obtain ⟨p2005, p2006, p2007, p2008, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn224 : ¬ c3 (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) := by
          intro h
          obtain ⟨p2009, p2010, p2011, p2012, p2013, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn225 : ¬ c4 (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) := by
          intro h
          obtain ⟨p2014, p2015, p2016, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn226 : ¬ c5 (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) := by
          intro h
          obtain ⟨p2017, p2018, p2019, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn222 hn223 hn224 hn225 hn226]
        show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (op v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
        by_cases hm227 : c1 v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
        · obtain ⟨p2020, p2021, p2022, ea227, eb227⟩ := c1_elim hm227
          have e227_0 : (node (node p2020 p2020) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node (node p2020 p2020) (node p2020 p2020)) p2022))) = v2 := by grind
          subst e227_0
          have e227_1 : (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) = p2021 := by grind
          subst e227_1
          rw [op_c1 hm227]
          show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
          have hn228 : ¬ c1 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)) := by
            intro h
            obtain ⟨p2033, p2034, p2035, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn229 : ¬ c2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)) := by
            intro h
            obtain ⟨p2036, p2037, p2038, p2039, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn230 : ¬ c3 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)) := by
            intro h
            obtain ⟨p2040, p2041, p2042, p2043, p2044, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn231 : ¬ c4 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)) := by
            intro h
            obtain ⟨p2045, p2046, p2047, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn232 : ¬ c5 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)) := by
            intro h
            obtain ⟨p2048, p2049, p2050, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn228 hn229 hn230 hn231 hn232]
          show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
          have hn233 : ¬ c1 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))) := by
            intro h
            obtain ⟨p2051, p2052, p2053, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn234 : ¬ c2 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))) := by
            intro h
            obtain ⟨p2054, p2055, p2056, p2057, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn235 : ¬ c3 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))) := by
            intro h
            obtain ⟨p2058, p2059, p2060, p2061, p2062, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn236 : ¬ c4 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))) := by
            intro h
            obtain ⟨p2063, p2064, p2065, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn237 : ¬ c5 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))) := by
            intro h
            obtain ⟨p2066, p2067, p2068, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn233 hn234 hn235 hn236 hn237]
          show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
          have hn238 : ¬ c1 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)))) := by
            intro h
            obtain ⟨p2069, p2070, p2071, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn239 : ¬ c2 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)))) := by
            intro h
            obtain ⟨p2072, p2073, p2074, p2075, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn240 : ¬ c3 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)))) := by
            intro h
            obtain ⟨p2076, p2077, p2078, p2079, p2080, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn241 : ¬ c4 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)))) := by
            intro h
            obtain ⟨p2081, p2082, p2083, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn242 : ¬ c5 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020)))) := by
            intro h
            obtain ⟨p2084, p2085, p2086, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn238 hn239 hn240 hn241 hn242]
          show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
          have hn243 : ¬ c1 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
            intro h
            obtain ⟨p2087, p2088, p2089, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn244 : ¬ c2 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
            intro h
            obtain ⟨p2090, p2091, p2092, p2093, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy245 : c3 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2020 p2020) (node p2020 p2020))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := c3_intro p1987 (node p1985 p1985) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p1989 (node (node p2020 p2020) (node p2020 p2020))
          rw [op_c3 hn243 hn244 hy245]
          show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
          rfl
        · have hn246 : ¬ c2 v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) := by
            intro h
            obtain ⟨p2099, p2100, p2101, p2102, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node p1985 p1985) p1987 p2101 p1989
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm247 : c3 v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
          · obtain ⟨p2110, p2111, p2112, p2113, p2114, ea247, eb247⟩ := c3_elim hm247
            have e247_0 : (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p2114))) = v2 := by grind
            subst e247_0
            have e247_1 : p1985 = p2110 := by grind
            subst e247_1
            have e247_2 : p1986 = p2111 := by grind
            subst e247_2
            have e247_3 : p1987 = p2112 := by grind
            subst e247_3
            have e247_4 : p1988 = p2113 := by grind
            subst e247_4
            rw [op_c3 hm227 hn246 hm247]
            show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
            have hn248 : ¬ c1 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987) := by
              intro h
              obtain ⟨p2130, p2131, p2132, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn249 : ¬ c2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987) := by
              intro h
              obtain ⟨p2133, p2134, p2135, p2136, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn250 : ¬ c3 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987) := by
              intro h
              obtain ⟨p2137, p2138, p2139, p2140, p2141, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn251 : ¬ c4 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987) := by
              intro h
              obtain ⟨p2142, p2143, p2144, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn252 : ¬ c5 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987) := by
              intro h
              obtain ⟨p2145, p2146, p2147, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn248 hn249 hn250 hn251 hn252]
            show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
            have hn253 : ¬ c1 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)) := by
              intro h
              obtain ⟨p2148, p2149, p2150, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn254 : ¬ c2 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)) := by
              intro h
              obtain ⟨p2151, p2152, p2153, p2154, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn255 : ¬ c3 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)) := by
              intro h
              obtain ⟨p2155, p2156, p2157, p2158, p2159, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn256 : ¬ c4 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)) := by
              intro h
              obtain ⟨p2160, p2161, p2162, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn257 : ¬ c5 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)) := by
              intro h
              obtain ⟨p2163, p2164, p2165, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn253 hn254 hn255 hn256 hn257]
            show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
            have hn258 : ¬ c1 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987))) := by
              intro h
              obtain ⟨p2166, p2167, p2168, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn259 : ¬ c2 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987))) := by
              intro h
              obtain ⟨p2169, p2170, p2171, p2172, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn260 : ¬ c3 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987))) := by
              intro h
              obtain ⟨p2173, p2174, p2175, p2176, p2177, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn261 : ¬ c4 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987))) := by
              intro h
              obtain ⟨p2178, p2179, p2180, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn262 : ¬ c5 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987))) := by
              intro h
              obtain ⟨p2181, p2182, p2183, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn258 hn259 hn260 hn261 hn262]
            show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
            have hn263 : ¬ c1 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
              intro h
              obtain ⟨p2184, p2185, p2186, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn264 : ¬ c2 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
              intro h
              obtain ⟨p2187, p2188, p2189, p2190, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy265 : c3 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p1987 p1987)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := c3_intro p1987 (node p1985 p1985) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p1989 (node p1987 p1987)
            rw [op_c3 hn263 hn264 hy265]
            show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
            rfl
          · by_cases hm266 : c4 v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
            · obtain ⟨p2196, p2197, p2198, ea266, eb266⟩ := c4_elim hm266
              have e266_0 : (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p2197 p2197)) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p2197 p2197) p2198))) = v2 := by grind
              subst e266_0
              have e266_1 : (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) = p2196 := by grind
              subst e266_1
              rw [op_c4 hm227 hn246 hm247 hm266]
              show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
              have hn267 : ¬ c1 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197) := by
                intro h
                obtain ⟨p2217, p2218, p2219, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn268 : ¬ c2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197) := by
                intro h
                obtain ⟨p2220, p2221, p2222, p2223, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c3 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197) := by
                intro h
                obtain ⟨p2224, p2225, p2226, p2227, p2228, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn270 : ¬ c4 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197) := by
                intro h
                obtain ⟨p2229, p2230, p2231, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn271 : ¬ c5 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197) := by
                intro h
                obtain ⟨p2232, p2233, p2234, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn267 hn268 hn269 hn270 hn271]
              show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
              have hn272 : ¬ c1 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)) := by
                intro h
                obtain ⟨p2235, p2236, p2237, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn273 : ¬ c2 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)) := by
                intro h
                obtain ⟨p2238, p2239, p2240, p2241, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn274 : ¬ c3 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)) := by
                intro h
                obtain ⟨p2242, p2243, p2244, p2245, p2246, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn275 : ¬ c4 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)) := by
                intro h
                obtain ⟨p2247, p2248, p2249, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn276 : ¬ c5 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)) := by
                intro h
                obtain ⟨p2250, p2251, p2252, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn272 hn273 hn274 hn275 hn276]
              show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
              have hn277 : ¬ c1 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197))) := by
                intro h
                obtain ⟨p2253, p2254, p2255, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn278 : ¬ c2 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197))) := by
                intro h
                obtain ⟨p2256, p2257, p2258, p2259, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn279 : ¬ c3 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197))) := by
                intro h
                obtain ⟨p2260, p2261, p2262, p2263, p2264, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c4 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197))) := by
                intro h
                obtain ⟨p2265, p2266, p2267, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c5 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197))) := by
                intro h
                obtain ⟨p2268, p2269, p2270, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn277 hn278 hn279 hn280 hn281]
              show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
              have hn282 : ¬ c1 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                intro h
                obtain ⟨p2271, p2272, p2273, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn283 : ¬ c2 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                intro h
                obtain ⟨p2274, p2275, p2276, p2277, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy284 : c3 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2197 p2197)))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := c3_intro p1987 (node p1985 p1985) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p1989 (node p2197 p2197)
              rw [op_c3 hn282 hn283 hy284]
              show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
              rfl
            · by_cases hm285 : c5 v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
              · obtain ⟨p2283, p2284, p2285, ea285, eb285⟩ := c5_elim hm285
                have e285_0 : (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p2284) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node p2284 (node p2285 p2284)))) = v2 := by grind
                subst e285_0
                have e285_1 : (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) = p2283 := by grind
                subst e285_1
                rw [op_c5 hm227 hn246 hm247 hm266 hm285]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn286 : ¬ c1 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284 := by
                  intro h
                  obtain ⟨p2307, p2308, p2309, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn287 : ¬ c2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284 := by
                  intro h
                  obtain ⟨p2310, p2311, p2312, p2313, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn288 : ¬ c3 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284 := by
                  intro h
                  obtain ⟨p2314, p2315, p2316, p2317, p2318, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn289 : ¬ c4 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284 := by
                  intro h
                  obtain ⟨p2319, p2320, p2321, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn290 : ¬ c5 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284 := by
                  intro h
                  obtain ⟨p2322, p2323, p2324, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn286 hn287 hn288 hn289 hn290]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn291 : ¬ c1 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284) := by
                  intro h
                  obtain ⟨p2325, p2326, p2327, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn292 : ¬ c2 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284) := by
                  intro h
                  obtain ⟨p2328, p2329, p2330, p2331, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn293 : ¬ c3 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284) := by
                  intro h
                  obtain ⟨p2332, p2333, p2334, p2335, p2336, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn294 : ¬ c4 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284) := by
                  intro h
                  obtain ⟨p2337, p2338, p2339, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn295 : ¬ c5 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284) := by
                  intro h
                  obtain ⟨p2340, p2341, p2342, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn291 hn292 hn293 hn294 hn295]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn296 : ¬ c1 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284)) := by
                  intro h
                  obtain ⟨p2343, p2344, p2345, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn297 : ¬ c2 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284)) := by
                  intro h
                  obtain ⟨p2346, p2347, p2348, p2349, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn298 : ¬ c3 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284)) := by
                  intro h
                  obtain ⟨p2350, p2351, p2352, p2353, p2354, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn299 : ¬ c4 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284)) := by
                  intro h
                  obtain ⟨p2355, p2356, p2357, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn300 : ¬ c5 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284)) := by
                  intro h
                  obtain ⟨p2358, p2359, p2360, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn296 hn297 hn298 hn299 hn300]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn301 : ¬ c1 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                  intro h
                  obtain ⟨p2361, p2362, p2363, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn302 : ¬ c2 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                  intro h
                  obtain ⟨p2364, p2365, p2366, p2367, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy303 : c3 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) p2284))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := c3_intro p1987 (node p1985 p1985) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p1989 p2284
                rw [op_c3 hn301 hn302 hy303]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
                rfl
              · rw [op_free hm227 hn246 hm247 hm266 hm285]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (op (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn304 : ¬ c1 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))) := by
                  intro h
                  obtain ⟨p2373, p2374, p2375, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn305 : ¬ c2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))) := by
                  intro h
                  obtain ⟨p2376, p2377, p2378, p2379, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn306 : ¬ c3 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))) := by
                  intro h
                  obtain ⟨p2380, p2381, p2382, p2383, p2384, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn307 : ¬ c4 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))) := by
                  intro h
                  obtain ⟨p2385, p2386, p2387, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn308 : ¬ c5 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))) := by
                  intro h
                  obtain ⟨p2388, p2389, p2390, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn304 hn305 hn306 hn307 hn308]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (op (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn309 : ¬ c1 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))) := by
                  intro h
                  obtain ⟨p2391, p2392, p2393, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn310 : ¬ c2 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))) := by
                  intro h
                  obtain ⟨p2394, p2395, p2396, p2397, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn311 : ¬ c3 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))) := by
                  intro h
                  obtain ⟨p2398, p2399, p2400, p2401, p2402, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn312 : ¬ c4 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))) := by
                  intro h
                  obtain ⟨p2403, p2404, p2405, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn313 : ¬ c5 (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))) := by
                  intro h
                  obtain ⟨p2406, p2407, p2408, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn309 hn310 hn311 hn312 hn313]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (op (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn314 : ¬ c1 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))))) := by
                  intro h
                  obtain ⟨p2409, p2410, p2411, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn315 : ¬ c2 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))))) := by
                  intro h
                  obtain ⟨p2412, p2413, p2414, p2415, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn316 : ¬ c3 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))))) := by
                  intro h
                  obtain ⟨p2416, p2417, p2418, p2419, p2420, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn317 : ¬ c4 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))))) := by
                  intro h
                  obtain ⟨p2421, p2422, p2423, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn318 : ¬ c5 (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))))) := by
                  intro h
                  obtain ⟨p2424, p2425, p2426, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn314 hn315 hn316 hn317 hn318]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (op (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))))
                have hn319 : ¬ c1 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                  intro h
                  obtain ⟨p2427, p2428, p2429, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn320 : ¬ c2 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := by
                  intro h
                  obtain ⟨p2430, p2431, p2432, p2433, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy321 : c3 (node (node p1987 p1987) (node (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))))) (node (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989))) (node (node p1985 p1985) (node (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) (node (node p1987 p1987) p1989)))) := c3_intro p1987 (node p1985 p1985) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) p1989 (node v2 (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))))
                rw [op_c3 hn319 hn320 hy321]
                show (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988)))) = (node (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))) (node p1986 (node (node p1987 p1987) (node (node p1985 p1985) p1988))))
                rfl
      · by_cases hm322 : c4 v1 v0
        · obtain ⟨p2439, p2440, p2441, ea322, eb322⟩ := c4_elim hm322
          have e322_0 : (node p2439 p2439) = v0 := by grind
          subst e322_0
          have e322_1 : (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) = v1 := by grind
          subst e322_1
          rw [op_c4 hm1 hm120 hm221 hm322]
          show (node p2439 p2439) = (op (op (node p2440 p2440) (op (op (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) (op v2 (node p2439 p2439))))) (op (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
          have hn323 : ¬ c1 (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) := by
            intro h
            obtain ⟨p2457, p2458, p2459, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn324 : ¬ c2 (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) := by
            intro h
            obtain ⟨p2460, p2461, p2462, p2463, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn325 : ¬ c3 (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) := by
            intro h
            obtain ⟨p2464, p2465, p2466, p2467, p2468, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn326 : ¬ c4 (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) := by
            intro h
            obtain ⟨p2469, p2470, p2471, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn327 : ¬ c5 (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) := by
            intro h
            obtain ⟨p2472, p2473, p2474, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn323 hn324 hn325 hn326 hn327]
          show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) (op v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
          by_cases hm328 : c1 v2 (node p2439 p2439)
          · obtain ⟨p2475, p2476, p2477, ea328, eb328⟩ := c1_elim hm328
            have e328_0 : (node (node p2475 p2475) (node (node p2439 p2439) (node (node (node p2475 p2475) (node p2475 p2475)) p2477))) = v2 := by grind
            subst e328_0
            have e328_1 : p2439 = p2476 := by grind
            subst e328_1
            rw [op_c1 hm328]
            show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
            have hn329 : ¬ c1 (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)) := by
              intro h
              obtain ⟨p2493, p2494, p2495, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn330 : ¬ c2 (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)) := by
              intro h
              obtain ⟨p2496, p2497, p2498, p2499, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn331 : ¬ c3 (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)) := by
              intro h
              obtain ⟨p2500, p2501, p2502, p2503, p2504, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn332 : ¬ c4 (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)) := by
              intro h
              obtain ⟨p2505, p2506, p2507, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn333 : ¬ c5 (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)) := by
              intro h
              obtain ⟨p2508, p2509, p2510, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn329 hn330 hn331 hn332 hn333]
            show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
            have hn334 : ¬ c1 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))) := by
              intro h
              obtain ⟨p2511, p2512, p2513, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn335 : ¬ c2 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))) := by
              intro h
              obtain ⟨p2514, p2515, p2516, p2517, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn336 : ¬ c3 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))) := by
              intro h
              obtain ⟨p2518, p2519, p2520, p2521, p2522, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn337 : ¬ c4 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))) := by
              intro h
              obtain ⟨p2523, p2524, p2525, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn338 : ¬ c5 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))) := by
              intro h
              obtain ⟨p2526, p2527, p2528, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn334 hn335 hn336 hn337 hn338]
            show (node p2439 p2439) = (op (op (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
            have hn339 : ¬ c1 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)))) := by
              intro h
              obtain ⟨p2529, p2530, p2531, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn340 : ¬ c2 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)))) := by
              intro h
              obtain ⟨p2532, p2533, p2534, p2535, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn341 : ¬ c3 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)))) := by
              intro h
              obtain ⟨p2536, p2537, p2538, p2539, p2540, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn342 : ¬ c4 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)))) := by
              intro h
              obtain ⟨p2541, p2542, p2543, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn343 : ¬ c5 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475)))) := by
              intro h
              obtain ⟨p2544, p2545, p2546, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn339 hn340 hn341 hn342 hn343]
            show (node p2439 p2439) = (op (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
            by_cases hm344 : c1 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
            · obtain ⟨p2547, p2548, p2549, ea344, eb344⟩ := c1_elim hm344
              have e344_0 : (node p2440 p2440) = p2439 := by grind
              subst e344_0
              have e344_1 : p2440 = p2547 := by grind
              subst e344_1
              have e344_2 : (node (node (node p2440 p2440) (node p2440 p2440)) (node (node (node p2440 p2440) (node p2440 p2440)) (node (node p2440 p2440) p2441))) = p2548 := by grind
              subst e344_2
              have e344_3 : (node (node p2475 p2475) (node p2475 p2475)) = p2549 := by grind
              subst e344_3
              rw [op_c1 hm344]
              show (node (node p2440 p2440) (node p2440 p2440)) = (node (node p2440 p2440) (node p2440 p2440))
              rfl
            · by_cases hm345 : c2 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
              · obtain ⟨p2565, p2566, p2567, p2568, ea345, eb345⟩ := c2_elim hm345
                have e345_0 : (node p2567 (node p2440 p2440)) = p2441 := by grind
                subst e345_0
                have e345_1 : (node p2440 p2440) = p2565 := by grind
                subst e345_1
                have e345_2 : p2439 = p2566 := by grind
                subst e345_2
                have e345_3 : (node (node p2475 p2475) (node p2475 p2475)) = p2568 := by grind
                subst e345_3
                rw [op_c2 hm344 hm345]
                show (node p2439 p2439) = (node p2439 p2439)
                rfl
              · have hy346 : c3 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node (node p2475 p2475) (node p2475 p2475))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node p2439 (node p2440 p2440)) p2439 p2441 (node (node p2475 p2475) (node p2475 p2475))
                rw [op_c3 hm344 hm345 hy346]
                show (node p2439 p2439) = (node p2439 p2439)
                rfl
          · by_cases hm347 : c2 v2 (node p2439 p2439)
            · obtain ⟨p2593, p2594, p2595, p2596, ea347, eb347⟩ := c2_elim hm347
              have e347_0 : (node p2593 (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2594 p2594) p2596))) = v2 := by grind
              subst e347_0
              have e347_1 : (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) = p2439 := by grind
              subst e347_1
              rw [op_c2 hm328 hm347]
              show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (op (op (node p2440 p2440) (op (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (op (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))))
              have hn348 : ¬ c1 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594) := by
                intro h
                obtain ⟨p2616, p2617, p2618, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn349 : ¬ c2 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594) := by
                intro h
                obtain ⟨p2619, p2620, p2621, p2622, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn350 : ¬ c3 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594) := by
                intro h
                obtain ⟨p2623, p2624, p2625, p2626, p2627, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn351 : ¬ c4 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594) := by
                intro h
                obtain ⟨p2628, p2629, p2630, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn352 : ¬ c5 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594) := by
                intro h
                obtain ⟨p2631, p2632, p2633, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn348 hn349 hn350 hn351 hn352]
              show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (op (op (node p2440 p2440) (op (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))))
              have hn353 : ¬ c1 (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)) := by
                intro h
                obtain ⟨p2634, p2635, p2636, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn354 : ¬ c2 (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)) := by
                intro h
                obtain ⟨p2637, p2638, p2639, p2640, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn355 : ¬ c3 (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)) := by
                intro h
                obtain ⟨p2641, p2642, p2643, p2644, p2645, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn356 : ¬ c4 (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)) := by
                intro h
                obtain ⟨p2646, p2647, p2648, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn357 : ¬ c5 (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)) := by
                intro h
                obtain ⟨p2649, p2650, p2651, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn353 hn354 hn355 hn356 hn357]
              show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (op (op (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))))
              have hn358 : ¬ c1 (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594))) := by
                intro h
                obtain ⟨p2652, p2653, p2654, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn359 : ¬ c2 (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594))) := by
                intro h
                obtain ⟨p2655, p2656, p2657, p2658, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn360 : ¬ c3 (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594))) := by
                intro h
                obtain ⟨p2659, p2660, p2661, p2662, p2663, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn361 : ¬ c4 (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594))) := by
                intro h
                obtain ⟨p2664, p2665, p2666, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn362 : ¬ c5 (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594))) := by
                intro h
                obtain ⟨p2667, p2668, p2669, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn358 hn359 hn360 hn361 hn362]
              show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (op (node (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))))
              have hn363 : ¬ c1 (node (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) := by
                intro h
                obtain ⟨p2670, p2671, p2672, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm364 : c2 (node (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))))
              · obtain ⟨p2673, p2674, p2675, p2676, ea364, eb364⟩ := c2_elim hm364
                have e364_0 : (node p2675 (node p2440 p2440)) = p2441 := by grind
                subst e364_0
                have e364_1 : (node p2440 p2440) = p2673 := by grind
                subst e364_1
                have e364_2 : (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) = p2674 := by grind
                subst e364_2
                have e364_3 : (node p2594 p2594) = p2676 := by grind
                subst e364_3
                rw [op_c2 hn363 hm364]
                show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))))
                rfl
              · have hy365 : c3 (node (node p2440 p2440) (node (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node p2594 p2594)))) (node (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441))) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node p2440 p2440)) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) p2441 (node p2594 p2594)
                rw [op_c3 hn363 hm364 hy365]
                show (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593))))) = (node (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))) (node (node p2594 p2593) (node (node p2594 p2594) (node p2593 (node p2595 p2593)))))
                rfl
            · by_cases hm366 : c3 v2 (node p2439 p2439)
              · obtain ⟨p2701, p2702, p2703, p2704, p2705, ea366, eb366⟩ := c3_elim hm366
                have e366_0 : (node (node p2701 p2701) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2703 p2703) p2705))) = v2 := by grind
                subst e366_0
                have e366_1 : (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) = p2439 := by grind
                subst e366_1
                rw [op_c3 hm328 hm347 hm366]
                show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (op (op (node p2440 p2440) (op (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (op (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))))
                have hn367 : ¬ c1 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703) := by
                  intro h
                  obtain ⟨p2730, p2731, p2732, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn368 : ¬ c2 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703) := by
                  intro h
                  obtain ⟨p2733, p2734, p2735, p2736, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn369 : ¬ c3 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703) := by
                  intro h
                  obtain ⟨p2737, p2738, p2739, p2740, p2741, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn370 : ¬ c4 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703) := by
                  intro h
                  obtain ⟨p2742, p2743, p2744, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn371 : ¬ c5 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703) := by
                  intro h
                  obtain ⟨p2745, p2746, p2747, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn367 hn368 hn369 hn370 hn371]
                show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (op (op (node p2440 p2440) (op (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))))
                have hn372 : ¬ c1 (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)) := by
                  intro h
                  obtain ⟨p2748, p2749, p2750, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn373 : ¬ c2 (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)) := by
                  intro h
                  obtain ⟨p2751, p2752, p2753, p2754, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn374 : ¬ c3 (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)) := by
                  intro h
                  obtain ⟨p2755, p2756, p2757, p2758, p2759, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn375 : ¬ c4 (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)) := by
                  intro h
                  obtain ⟨p2760, p2761, p2762, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn376 : ¬ c5 (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)) := by
                  intro h
                  obtain ⟨p2763, p2764, p2765, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn372 hn373 hn374 hn375 hn376]
                show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (op (op (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))))
                have hn377 : ¬ c1 (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703))) := by
                  intro h
                  obtain ⟨p2766, p2767, p2768, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn378 : ¬ c2 (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703))) := by
                  intro h
                  obtain ⟨p2769, p2770, p2771, p2772, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn379 : ¬ c3 (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703))) := by
                  intro h
                  obtain ⟨p2773, p2774, p2775, p2776, p2777, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn380 : ¬ c4 (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703))) := by
                  intro h
                  obtain ⟨p2778, p2779, p2780, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn381 : ¬ c5 (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703))) := by
                  intro h
                  obtain ⟨p2781, p2782, p2783, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn377 hn378 hn379 hn380 hn381]
                show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (op (node (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))))
                by_cases hm382 : c1 (node (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))))
                · obtain ⟨p2784, p2785, p2786, ea382, eb382⟩ := c1_elim hm382
                  have e382_0 : (node (node p2703 p2703) (node (node p2701 p2701) p2704)) = p2440 := by grind
                  subst e382_0
                  have e382_1 : (node (node p2703 p2703) (node (node p2701 p2701) p2704)) = p2702 := by grind
                  subst e382_1
                  have e382_2 : (node (node p2703 p2703) (node (node p2701 p2701) p2704)) = p2784 := by grind
                  subst e382_2
                  have e382_3 : (node (node (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))) p2441))) = p2785 := by grind
                  subst e382_3
                  have e382_4 : (node p2703 p2703) = p2786 := by grind
                  subst e382_4
                  rw [op_c1 hm382]
                  show (node (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (node (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node (node (node p2703 p2703) (node (node p2701 p2701) p2704)) (node (node p2703 p2703) (node (node p2701 p2701) p2704))))
                  rfl
                · by_cases hm383 : c2 (node (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))))
                  · obtain ⟨p2809, p2810, p2811, p2812, ea383, eb383⟩ := c2_elim hm383
                    have e383_0 : (node p2811 (node p2440 p2440)) = p2441 := by grind
                    subst e383_0
                    have e383_1 : (node p2440 p2440) = p2809 := by grind
                    subst e383_1
                    have e383_2 : (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) = p2810 := by grind
                    subst e383_2
                    have e383_3 : (node p2703 p2703) = p2812 := by grind
                    subst e383_3
                    rw [op_c2 hm382 hm383]
                    show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))))
                    rfl
                  · have hy384 : c3 (node (node p2440 p2440) (node (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node p2703 p2703)))) (node (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441))) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2440 p2440)) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) p2441 (node p2703 p2703)
                    rw [op_c3 hm382 hm383 hy384]
                    show (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704)))) = (node (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))) (node p2702 (node (node p2703 p2703) (node (node p2701 p2701) p2704))))
                    rfl
              · by_cases hm385 : c4 v2 (node p2439 p2439)
                · obtain ⟨p2844, p2845, p2846, ea385, eb385⟩ := c4_elim hm385
                  have e385_0 : (node (node p2439 (node p2845 p2845)) (node (node p2439 p2439) (node (node p2845 p2845) p2846))) = v2 := by grind
                  subst e385_0
                  have e385_1 : p2439 = p2844 := by grind
                  subst e385_1
                  rw [op_c4 hm328 hm347 hm366 hm385]
                  show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                  have hn386 : ¬ c1 (node p2439 p2439) (node p2845 p2845) := by
                    intro h
                    obtain ⟨p2874, p2875, p2876, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn387 : ¬ c2 (node p2439 p2439) (node p2845 p2845) := by
                    intro h
                    obtain ⟨p2877, p2878, p2879, p2880, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn388 : ¬ c3 (node p2439 p2439) (node p2845 p2845) := by
                    intro h
                    obtain ⟨p2881, p2882, p2883, p2884, p2885, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn389 : ¬ c4 (node p2439 p2439) (node p2845 p2845) := by
                    intro h
                    obtain ⟨p2886, p2887, p2888, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn390 : ¬ c5 (node p2439 p2439) (node p2845 p2845) := by
                    intro h
                    obtain ⟨p2889, p2890, p2891, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn386 hn387 hn388 hn389 hn390]
                  show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                  have hn391 : ¬ c1 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)) := by
                    intro h
                    obtain ⟨p2892, p2893, p2894, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn392 : ¬ c2 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)) := by
                    intro h
                    obtain ⟨p2895, p2896, p2897, p2898, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn393 : ¬ c3 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)) := by
                    intro h
                    obtain ⟨p2899, p2900, p2901, p2902, p2903, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn394 : ¬ c4 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)) := by
                    intro h
                    obtain ⟨p2904, p2905, p2906, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn395 : ¬ c5 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)) := by
                    intro h
                    obtain ⟨p2907, p2908, p2909, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn391 hn392 hn393 hn394 hn395]
                  show (node p2439 p2439) = (op (op (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                  have hn396 : ¬ c1 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845))) := by
                    intro h
                    obtain ⟨p2910, p2911, p2912, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn397 : ¬ c2 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845))) := by
                    intro h
                    obtain ⟨p2913, p2914, p2915, p2916, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn398 : ¬ c3 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845))) := by
                    intro h
                    obtain ⟨p2917, p2918, p2919, p2920, p2921, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn399 : ¬ c4 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845))) := by
                    intro h
                    obtain ⟨p2922, p2923, p2924, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn400 : ¬ c5 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845))) := by
                    intro h
                    obtain ⟨p2925, p2926, p2927, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn396 hn397 hn398 hn399 hn400]
                  show (node p2439 p2439) = (op (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                  by_cases hm401 : c1 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                  · obtain ⟨p2928, p2929, p2930, ea401, eb401⟩ := c1_elim hm401
                    have e401_0 : (node p2440 p2440) = p2439 := by grind
                    subst e401_0
                    have e401_1 : p2440 = p2928 := by grind
                    subst e401_1
                    have e401_2 : (node (node (node p2440 p2440) (node p2440 p2440)) (node (node (node p2440 p2440) (node p2440 p2440)) (node (node p2440 p2440) p2441))) = p2929 := by grind
                    subst e401_2
                    have e401_3 : (node p2845 p2845) = p2930 := by grind
                    subst e401_3
                    rw [op_c1 hm401]
                    show (node (node p2440 p2440) (node p2440 p2440)) = (node (node p2440 p2440) (node p2440 p2440))
                    rfl
                  · by_cases hm402 : c2 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                    · obtain ⟨p2958, p2959, p2960, p2961, ea402, eb402⟩ := c2_elim hm402
                      have e402_0 : (node p2960 (node p2440 p2440)) = p2441 := by grind
                      subst e402_0
                      have e402_1 : (node p2440 p2440) = p2958 := by grind
                      subst e402_1
                      have e402_2 : p2439 = p2959 := by grind
                      subst e402_2
                      have e402_3 : (node p2845 p2845) = p2961 := by grind
                      subst e402_3
                      rw [op_c2 hm401 hm402]
                      show (node p2439 p2439) = (node p2439 p2439)
                      rfl
                    · have hy403 : c3 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node p2845 p2845)))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node p2439 (node p2440 p2440)) p2439 p2441 (node p2845 p2845)
                      rw [op_c3 hm401 hm402 hy403]
                      show (node p2439 p2439) = (node p2439 p2439)
                      rfl
                · by_cases hm404 : c5 v2 (node p2439 p2439)
                  · obtain ⟨p2998, p2999, p3000, ea404, eb404⟩ := c5_elim hm404
                    have e404_0 : (node (node p2439 p2999) (node (node p2439 p2439) (node p2999 (node p3000 p2999)))) = v2 := by grind
                    subst e404_0
                    have e404_1 : p2439 = p2998 := by grind
                    subst e404_1
                    rw [op_c5 hm328 hm347 hm366 hm385 hm404]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn405 : ¬ c1 (node p2439 p2439) p2999 := by
                      intro h
                      obtain ⟨p3031, p3032, p3033, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn406 : ¬ c2 (node p2439 p2439) p2999 := by
                      intro h
                      obtain ⟨p3034, p3035, p3036, p3037, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn407 : ¬ c3 (node p2439 p2439) p2999 := by
                      intro h
                      obtain ⟨p3038, p3039, p3040, p3041, p3042, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn408 : ¬ c4 (node p2439 p2439) p2999 := by
                      intro h
                      obtain ⟨p3043, p3044, p3045, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn409 : ¬ c5 (node p2439 p2439) p2999 := by
                      intro h
                      obtain ⟨p3046, p3047, p3048, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn405 hn406 hn407 hn408 hn409]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn410 : ¬ c1 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999) := by
                      intro h
                      obtain ⟨p3049, p3050, p3051, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn411 : ¬ c2 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999) := by
                      intro h
                      obtain ⟨p3052, p3053, p3054, p3055, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn412 : ¬ c3 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999) := by
                      intro h
                      obtain ⟨p3056, p3057, p3058, p3059, p3060, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn413 : ¬ c4 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999) := by
                      intro h
                      obtain ⟨p3061, p3062, p3063, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn414 : ¬ c5 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999) := by
                      intro h
                      obtain ⟨p3064, p3065, p3066, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn410 hn411 hn412 hn413 hn414]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn415 : ¬ c1 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999)) := by
                      intro h
                      obtain ⟨p3067, p3068, p3069, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn416 : ¬ c2 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999)) := by
                      intro h
                      obtain ⟨p3070, p3071, p3072, p3073, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn417 : ¬ c3 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999)) := by
                      intro h
                      obtain ⟨p3074, p3075, p3076, p3077, p3078, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn418 : ¬ c4 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999)) := by
                      intro h
                      obtain ⟨p3079, p3080, p3081, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn419 : ¬ c5 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999)) := by
                      intro h
                      obtain ⟨p3082, p3083, p3084, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn415 hn416 hn417 hn418 hn419]
                    show (node p2439 p2439) = (op (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    by_cases hm420 : c1 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                    · obtain ⟨p3085, p3086, p3087, ea420, eb420⟩ := c1_elim hm420
                      have e420_0 : (node p2440 p2440) = p2439 := by grind
                      subst e420_0
                      have e420_1 : p2440 = p3085 := by grind
                      subst e420_1
                      have e420_2 : (node (node (node p2440 p2440) (node p2440 p2440)) (node (node (node p2440 p2440) (node p2440 p2440)) (node (node p2440 p2440) p2441))) = p3086 := by grind
                      subst e420_2
                      have e420_3 : p2999 = p3087 := by grind
                      subst e420_3
                      rw [op_c1 hm420]
                      show (node (node p2440 p2440) (node p2440 p2440)) = (node (node p2440 p2440) (node p2440 p2440))
                      rfl
                    · by_cases hm421 : c2 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                      · obtain ⟨p3118, p3119, p3120, p3121, ea421, eb421⟩ := c2_elim hm421
                        have e421_0 : (node p3120 (node p2440 p2440)) = p2441 := by grind
                        subst e421_0
                        have e421_1 : (node p2440 p2440) = p3118 := by grind
                        subst e421_1
                        have e421_2 : p2439 = p3119 := by grind
                        subst e421_2
                        have e421_3 : p2999 = p3121 := by grind
                        subst e421_3
                        rw [op_c2 hm420 hm421]
                        show (node p2439 p2439) = (node p2439 p2439)
                        rfl
                      · have hy422 : c3 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) p2999))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node p2439 (node p2440 p2440)) p2439 p2441 p2999
                        rw [op_c3 hm420 hm421 hy422]
                        show (node p2439 p2439) = (node p2439 p2439)
                        rfl
                  · rw [op_free hm328 hm347 hm366 hm385 hm404]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (op (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn423 : ¬ c1 (node p2439 p2439) (node v2 (node p2439 p2439)) := by
                      intro h
                      obtain ⟨p3161, p3162, p3163, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn424 : ¬ c2 (node p2439 p2439) (node v2 (node p2439 p2439)) := by
                      intro h
                      obtain ⟨p3164, p3165, p3166, p3167, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn425 : ¬ c3 (node p2439 p2439) (node v2 (node p2439 p2439)) := by
                      intro h
                      obtain ⟨p3168, p3169, p3170, p3171, p3172, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn426 : ¬ c4 (node p2439 p2439) (node v2 (node p2439 p2439)) := by
                      intro h
                      obtain ⟨p3173, p3174, p3175, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn427 : ¬ c5 (node p2439 p2439) (node v2 (node p2439 p2439)) := by
                      intro h
                      obtain ⟨p3176, p3177, p3178, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn423 hn424 hn425 hn426 hn427]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (op (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn428 : ¬ c1 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))) := by
                      intro h
                      obtain ⟨p3179, p3180, p3181, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn429 : ¬ c2 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))) := by
                      intro h
                      obtain ⟨p3182, p3183, p3184, p3185, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn430 : ¬ c3 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))) := by
                      intro h
                      obtain ⟨p3186, p3187, p3188, p3189, p3190, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn431 : ¬ c4 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))) := by
                      intro h
                      obtain ⟨p3191, p3192, p3193, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn432 : ¬ c5 (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))) := by
                      intro h
                      obtain ⟨p3194, p3195, p3196, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn428 hn429 hn430 hn431 hn432]
                    show (node p2439 p2439) = (op (op (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    have hn433 : ¬ c1 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439)))) := by
                      intro h
                      obtain ⟨p3197, p3198, p3199, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn434 : ¬ c2 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439)))) := by
                      intro h
                      obtain ⟨p3200, p3201, p3202, p3203, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn435 : ¬ c3 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439)))) := by
                      intro h
                      obtain ⟨p3204, p3205, p3206, p3207, p3208, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn436 : ¬ c4 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439)))) := by
                      intro h
                      obtain ⟨p3209, p3210, p3211, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn437 : ¬ c5 (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439)))) := by
                      intro h
                      obtain ⟨p3212, p3213, p3214, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn433 hn434 hn435 hn436 hn437]
                    show (node p2439 p2439) = (op (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))))
                    by_cases hm438 : c1 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                    · obtain ⟨p3215, p3216, p3217, ea438, eb438⟩ := c1_elim hm438
                      have e438_0 : (node p2440 p2440) = p2439 := by grind
                      subst e438_0
                      have e438_1 : p2440 = p3215 := by grind
                      subst e438_1
                      have e438_2 : (node (node (node p2440 p2440) (node p2440 p2440)) (node (node (node p2440 p2440) (node p2440 p2440)) (node (node p2440 p2440) p2441))) = p3216 := by grind
                      subst e438_2
                      have e438_3 : (node v2 (node (node p2440 p2440) (node p2440 p2440))) = p3217 := by grind
                      subst e438_3
                      rw [op_c1 hm438]
                      show (node (node p2440 p2440) (node p2440 p2440)) = (node (node p2440 p2440) (node p2440 p2440))
                      rfl
                    · by_cases hm439 : c2 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))))
                      · obtain ⟨p3251, p3252, p3253, p3254, ea439, eb439⟩ := c2_elim hm439
                        have e439_0 : (node p3253 (node p2440 p2440)) = p2441 := by grind
                        subst e439_0
                        have e439_1 : (node p2440 p2440) = p3251 := by grind
                        subst e439_1
                        have e439_2 : p2439 = p3252 := by grind
                        subst e439_2
                        have e439_3 : (node v2 (node p2439 p2439)) = p3254 := by grind
                        subst e439_3
                        rw [op_c2 hm438 hm439]
                        show (node p2439 p2439) = (node p2439 p2439)
                        rfl
                      · have hy440 : c3 (node (node p2440 p2440) (node (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) (node (node p2439 p2439) (node v2 (node p2439 p2439))))) (node (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441))) (node (node p2439 (node p2440 p2440)) (node (node p2439 p2439) (node (node p2440 p2440) p2441)))) := c3_intro p2440 (node p2439 (node p2440 p2440)) p2439 p2441 (node v2 (node p2439 p2439))
                        rw [op_c3 hm438 hm439 hy440]
                        show (node p2439 p2439) = (node p2439 p2439)
                        rfl
        · by_cases hm441 : c5 v1 v0
          · obtain ⟨p3297, p3298, p3299, ea441, eb441⟩ := c5_elim hm441
            have e441_0 : (node p3297 p3297) = v0 := by grind
            subst e441_0
            have e441_1 : (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) = v1 := by grind
            subst e441_1
            rw [op_c5 hm1 hm120 hm221 hm322 hm441]
            show (node p3297 p3297) = (op (op p3298 (op (op (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) (op v2 (node p3297 p3297))))) (op (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
            have hn442 : ¬ c1 (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) := by
              intro h
              obtain ⟨p3318, p3319, p3320, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn443 : ¬ c2 (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) := by
              intro h
              obtain ⟨p3321, p3322, p3323, p3324, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn444 : ¬ c3 (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) := by
              intro h
              obtain ⟨p3325, p3326, p3327, p3328, p3329, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn445 : ¬ c4 (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) := by
              intro h
              obtain ⟨p3330, p3331, p3332, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn446 : ¬ c5 (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) := by
              intro h
              obtain ⟨p3333, p3334, p3335, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn442 hn443 hn444 hn445 hn446]
            show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) (op v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
            by_cases hm447 : c1 v2 (node p3297 p3297)
            · obtain ⟨p3336, p3337, p3338, ea447, eb447⟩ := c1_elim hm447
              have e447_0 : (node (node p3336 p3336) (node (node p3297 p3297) (node (node (node p3336 p3336) (node p3336 p3336)) p3338))) = v2 := by grind
              subst e447_0
              have e447_1 : p3297 = p3337 := by grind
              subst e447_1
              rw [op_c1 hm447]
              show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
              have hn448 : ¬ c1 (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)) := by
                intro h
                obtain ⟨p3357, p3358, p3359, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn449 : ¬ c2 (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)) := by
                intro h
                obtain ⟨p3360, p3361, p3362, p3363, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn450 : ¬ c3 (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)) := by
                intro h
                obtain ⟨p3364, p3365, p3366, p3367, p3368, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn451 : ¬ c4 (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)) := by
                intro h
                obtain ⟨p3369, p3370, p3371, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn452 : ¬ c5 (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)) := by
                intro h
                obtain ⟨p3372, p3373, p3374, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn448 hn449 hn450 hn451 hn452]
              show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
              have hn453 : ¬ c1 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))) := by
                intro h
                obtain ⟨p3375, p3376, p3377, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn454 : ¬ c2 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))) := by
                intro h
                obtain ⟨p3378, p3379, p3380, p3381, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn455 : ¬ c3 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))) := by
                intro h
                obtain ⟨p3382, p3383, p3384, p3385, p3386, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn456 : ¬ c4 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))) := by
                intro h
                obtain ⟨p3387, p3388, p3389, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn457 : ¬ c5 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))) := by
                intro h
                obtain ⟨p3390, p3391, p3392, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn453 hn454 hn455 hn456 hn457]
              show (node p3297 p3297) = (op (op p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
              have hn458 : ¬ c1 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)))) := by
                intro h
                obtain ⟨p3393, p3394, p3395, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn459 : ¬ c2 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)))) := by
                intro h
                obtain ⟨p3396, p3397, p3398, p3399, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn460 : ¬ c3 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)))) := by
                intro h
                obtain ⟨p3400, p3401, p3402, p3403, p3404, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn461 : ¬ c4 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)))) := by
                intro h
                obtain ⟨p3405, p3406, p3407, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn462 : ¬ c5 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336)))) := by
                intro h
                obtain ⟨p3408, p3409, p3410, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn458 hn459 hn460 hn461 hn462]
              show (node p3297 p3297) = (op (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
              have hn463 : ¬ c1 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := by
                intro h
                obtain ⟨p3411, p3412, p3413, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro (node p3411 p3411) p3411 (node p3299 (node p3411 p3411))
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy464 : c2 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node (node p3336 p3336) (node p3336 p3336))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := c2_intro p3298 p3297 p3299 (node (node p3336 p3336) (node p3336 p3336))
              rw [op_c2 hn463 hy464]
              show (node p3297 p3297) = (node p3297 p3297)
              rfl
            · by_cases hm465 : c2 v2 (node p3297 p3297)
              · obtain ⟨p3433, p3434, p3435, p3436, ea465, eb465⟩ := c2_elim hm465
                have e465_0 : (node p3433 (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node (node p3434 p3434) p3436))) = v2 := by grind
                subst e465_0
                have e465_1 : (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) = p3297 := by grind
                subst e465_1
                rw [op_c2 hm447 hm465]
                show (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) = (op (op p3298 (op (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (op (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))))
                have hn466 : ¬ c1 (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434) := by
                  intro h
                  obtain ⟨p3459, p3460, p3461, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn467 : ¬ c2 (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434) := by
                  intro h
                  obtain ⟨p3462, p3463, p3464, p3465, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn468 : ¬ c3 (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434) := by
                  intro h
                  obtain ⟨p3466, p3467, p3468, p3469, p3470, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn469 : ¬ c4 (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434) := by
                  intro h
                  obtain ⟨p3471, p3472, p3473, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn470 : ¬ c5 (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434) := by
                  intro h
                  obtain ⟨p3474, p3475, p3476, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn466 hn467 hn468 hn469 hn470]
                show (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) = (op (op p3298 (op (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))))
                have hn471 : ¬ c1 (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)) := by
                  intro h
                  obtain ⟨p3477, p3478, p3479, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn472 : ¬ c2 (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)) := by
                  intro h
                  obtain ⟨p3480, p3481, p3482, p3483, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn473 : ¬ c3 (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)) := by
                  intro h
                  obtain ⟨p3484, p3485, p3486, p3487, p3488, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn474 : ¬ c4 (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)) := by
                  intro h
                  obtain ⟨p3489, p3490, p3491, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn475 : ¬ c5 (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)) := by
                  intro h
                  obtain ⟨p3492, p3493, p3494, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn471 hn472 hn473 hn474 hn475]
                show (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) = (op (op p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))))
                have hn476 : ¬ c1 p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434))) := by
                  intro h
                  obtain ⟨p3495, p3496, p3497, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn477 : ¬ c2 p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434))) := by
                  intro h
                  obtain ⟨p3498, p3499, p3500, p3501, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn478 : ¬ c3 p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434))) := by
                  intro h
                  obtain ⟨p3502, p3503, p3504, p3505, p3506, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn479 : ¬ c4 p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434))) := by
                  intro h
                  obtain ⟨p3507, p3508, p3509, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn480 : ¬ c5 p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434))) := by
                  intro h
                  obtain ⟨p3510, p3511, p3512, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn476 hn477 hn478 hn479 hn480]
                show (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) = (op (node p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))))
                have hn481 : ¬ c1 (node p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) := by
                  intro h
                  obtain ⟨p3513, p3514, p3515, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy482 : c2 (node p3298 (node (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3434 p3434)))) (node (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298)))) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3298) (node (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) (node p3298 (node p3299 p3298))))) := c2_intro p3298 (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) p3299 (node p3434 p3434)
                rw [op_c2 hn481 hy482]
                show (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433))))) = (node (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))) (node (node p3434 p3433) (node (node p3434 p3434) (node p3433 (node p3435 p3433)))))
                rfl
              · by_cases hm483 : c3 v2 (node p3297 p3297)
                · obtain ⟨p3520, p3521, p3522, p3523, p3524, ea483, eb483⟩ := c3_elim hm483
                  have e483_0 : (node (node p3520 p3520) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node (node p3522 p3522) p3524))) = v2 := by grind
                  subst e483_0
                  have e483_1 : (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) = p3297 := by grind
                  subst e483_1
                  rw [op_c3 hm447 hm465 hm483]
                  show (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) = (op (op p3298 (op (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (op (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))))
                  have hn484 : ¬ c1 (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522) := by
                    intro h
                    obtain ⟨p3552, p3553, p3554, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn485 : ¬ c2 (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522) := by
                    intro h
                    obtain ⟨p3555, p3556, p3557, p3558, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn486 : ¬ c3 (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522) := by
                    intro h
                    obtain ⟨p3559, p3560, p3561, p3562, p3563, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn487 : ¬ c4 (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522) := by
                    intro h
                    obtain ⟨p3564, p3565, p3566, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn488 : ¬ c5 (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522) := by
                    intro h
                    obtain ⟨p3567, p3568, p3569, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn484 hn485 hn486 hn487 hn488]
                  show (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) = (op (op p3298 (op (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))))
                  have hn489 : ¬ c1 (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)) := by
                    intro h
                    obtain ⟨p3570, p3571, p3572, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn490 : ¬ c2 (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)) := by
                    intro h
                    obtain ⟨p3573, p3574, p3575, p3576, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn491 : ¬ c3 (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)) := by
                    intro h
                    obtain ⟨p3577, p3578, p3579, p3580, p3581, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn492 : ¬ c4 (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)) := by
                    intro h
                    obtain ⟨p3582, p3583, p3584, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn493 : ¬ c5 (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)) := by
                    intro h
                    obtain ⟨p3585, p3586, p3587, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn489 hn490 hn491 hn492 hn493]
                  show (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) = (op (op p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))))
                  have hn494 : ¬ c1 p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522))) := by
                    intro h
                    obtain ⟨p3588, p3589, p3590, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn495 : ¬ c2 p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522))) := by
                    intro h
                    obtain ⟨p3591, p3592, p3593, p3594, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn496 : ¬ c3 p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522))) := by
                    intro h
                    obtain ⟨p3595, p3596, p3597, p3598, p3599, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn497 : ¬ c4 p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522))) := by
                    intro h
                    obtain ⟨p3600, p3601, p3602, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn498 : ¬ c5 p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522))) := by
                    intro h
                    obtain ⟨p3603, p3604, p3605, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn494 hn495 hn496 hn497 hn498]
                  show (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) = (op (node p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))))
                  have hn499 : ¬ c1 (node p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) := by
                    intro h
                    obtain ⟨p3606, p3607, p3608, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro (node (node (node p3522 p3522) (node (node p3520 p3520) p3523)) (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node (node p3522 p3522) (node (node p3520 p3520) p3523)) (node p3299 (node (node (node p3522 p3522) (node (node p3520 p3520) p3523)) (node (node p3522 p3522) (node (node p3520 p3520) p3523))))
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy500 : c2 (node p3298 (node (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3522 p3522)))) (node (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298)))) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3298) (node (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) (node p3298 (node p3299 p3298))))) := c2_intro p3298 (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) p3299 (node p3522 p3522)
                  rw [op_c2 hn499 hy500]
                  show (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523)))) = (node (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))) (node p3521 (node (node p3522 p3522) (node (node p3520 p3520) p3523))))
                  rfl
                · by_cases hm501 : c4 v2 (node p3297 p3297)
                  · obtain ⟨p3628, p3629, p3630, ea501, eb501⟩ := c4_elim hm501
                    have e501_0 : (node (node p3297 (node p3629 p3629)) (node (node p3297 p3297) (node (node p3629 p3629) p3630))) = v2 := by grind
                    subst e501_0
                    have e501_1 : p3297 = p3628 := by grind
                    subst e501_1
                    rw [op_c4 hm447 hm465 hm483 hm501]
                    show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                    have hn502 : ¬ c1 (node p3297 p3297) (node p3629 p3629) := by
                      intro h
                      obtain ⟨p3661, p3662, p3663, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn503 : ¬ c2 (node p3297 p3297) (node p3629 p3629) := by
                      intro h
                      obtain ⟨p3664, p3665, p3666, p3667, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn504 : ¬ c3 (node p3297 p3297) (node p3629 p3629) := by
                      intro h
                      obtain ⟨p3668, p3669, p3670, p3671, p3672, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn505 : ¬ c4 (node p3297 p3297) (node p3629 p3629) := by
                      intro h
                      obtain ⟨p3673, p3674, p3675, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn506 : ¬ c5 (node p3297 p3297) (node p3629 p3629) := by
                      intro h
                      obtain ⟨p3676, p3677, p3678, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn502 hn503 hn504 hn505 hn506]
                    show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                    have hn507 : ¬ c1 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)) := by
                      intro h
                      obtain ⟨p3679, p3680, p3681, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn508 : ¬ c2 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)) := by
                      intro h
                      obtain ⟨p3682, p3683, p3684, p3685, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn509 : ¬ c3 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)) := by
                      intro h
                      obtain ⟨p3686, p3687, p3688, p3689, p3690, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn510 : ¬ c4 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)) := by
                      intro h
                      obtain ⟨p3691, p3692, p3693, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn511 : ¬ c5 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)) := by
                      intro h
                      obtain ⟨p3694, p3695, p3696, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn507 hn508 hn509 hn510 hn511]
                    show (node p3297 p3297) = (op (op p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                    have hn512 : ¬ c1 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629))) := by
                      intro h
                      obtain ⟨p3697, p3698, p3699, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn513 : ¬ c2 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629))) := by
                      intro h
                      obtain ⟨p3700, p3701, p3702, p3703, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn514 : ¬ c3 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629))) := by
                      intro h
                      obtain ⟨p3704, p3705, p3706, p3707, p3708, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn515 : ¬ c4 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629))) := by
                      intro h
                      obtain ⟨p3709, p3710, p3711, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn516 : ¬ c5 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629))) := by
                      intro h
                      obtain ⟨p3712, p3713, p3714, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn512 hn513 hn514 hn515 hn516]
                    show (node p3297 p3297) = (op (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                    have hn517 : ¬ c1 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := by
                      intro h
                      obtain ⟨p3715, p3716, p3717, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      have w := c4_intro (node p3715 p3715) p3715 (node p3299 (node p3715 p3715))
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy518 : c2 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node p3629 p3629)))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := c2_intro p3298 p3297 p3299 (node p3629 p3629)
                    rw [op_c2 hn517 hy518]
                    show (node p3297 p3297) = (node p3297 p3297)
                    rfl
                  · by_cases hm519 : c5 v2 (node p3297 p3297)
                    · obtain ⟨p3737, p3738, p3739, ea519, eb519⟩ := c5_elim hm519
                      have e519_0 : (node (node p3297 p3738) (node (node p3297 p3297) (node p3738 (node p3739 p3738)))) = v2 := by grind
                      subst e519_0
                      have e519_1 : p3297 = p3737 := by grind
                      subst e519_1
                      rw [op_c5 hm447 hm465 hm483 hm501 hm519]
                      show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn520 : ¬ c1 (node p3297 p3297) p3738 := by
                        intro h
                        obtain ⟨p3773, p3774, p3775, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn521 : ¬ c2 (node p3297 p3297) p3738 := by
                        intro h
                        obtain ⟨p3776, p3777, p3778, p3779, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn522 : ¬ c3 (node p3297 p3297) p3738 := by
                        intro h
                        obtain ⟨p3780, p3781, p3782, p3783, p3784, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn523 : ¬ c4 (node p3297 p3297) p3738 := by
                        intro h
                        obtain ⟨p3785, p3786, p3787, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn524 : ¬ c5 (node p3297 p3297) p3738 := by
                        intro h
                        obtain ⟨p3788, p3789, p3790, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn520 hn521 hn522 hn523 hn524]
                      show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn525 : ¬ c1 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738) := by
                        intro h
                        obtain ⟨p3791, p3792, p3793, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn526 : ¬ c2 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738) := by
                        intro h
                        obtain ⟨p3794, p3795, p3796, p3797, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn527 : ¬ c3 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738) := by
                        intro h
                        obtain ⟨p3798, p3799, p3800, p3801, p3802, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn528 : ¬ c4 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738) := by
                        intro h
                        obtain ⟨p3803, p3804, p3805, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn529 : ¬ c5 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738) := by
                        intro h
                        obtain ⟨p3806, p3807, p3808, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn525 hn526 hn527 hn528 hn529]
                      show (node p3297 p3297) = (op (op p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn530 : ¬ c1 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738)) := by
                        intro h
                        obtain ⟨p3809, p3810, p3811, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn531 : ¬ c2 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738)) := by
                        intro h
                        obtain ⟨p3812, p3813, p3814, p3815, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn532 : ¬ c3 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738)) := by
                        intro h
                        obtain ⟨p3816, p3817, p3818, p3819, p3820, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn533 : ¬ c4 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738)) := by
                        intro h
                        obtain ⟨p3821, p3822, p3823, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn534 : ¬ c5 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738)) := by
                        intro h
                        obtain ⟨p3824, p3825, p3826, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn530 hn531 hn532 hn533 hn534]
                      show (node p3297 p3297) = (op (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn535 : ¬ c1 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := by
                        intro h
                        obtain ⟨p3827, p3828, p3829, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        have w := c4_intro (node p3827 p3827) p3827 (node p3299 (node p3827 p3827))
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy536 : c2 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) p3738))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := c2_intro p3298 p3297 p3299 p3738
                      rw [op_c2 hn535 hy536]
                      show (node p3297 p3297) = (node p3297 p3297)
                      rfl
                    · rw [op_free hm447 hm465 hm483 hm501 hm519]
                      show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (op (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn537 : ¬ c1 (node p3297 p3297) (node v2 (node p3297 p3297)) := by
                        intro h
                        obtain ⟨p3849, p3850, p3851, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn538 : ¬ c2 (node p3297 p3297) (node v2 (node p3297 p3297)) := by
                        intro h
                        obtain ⟨p3852, p3853, p3854, p3855, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn539 : ¬ c3 (node p3297 p3297) (node v2 (node p3297 p3297)) := by
                        intro h
                        obtain ⟨p3856, p3857, p3858, p3859, p3860, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn540 : ¬ c4 (node p3297 p3297) (node v2 (node p3297 p3297)) := by
                        intro h
                        obtain ⟨p3861, p3862, p3863, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn541 : ¬ c5 (node p3297 p3297) (node v2 (node p3297 p3297)) := by
                        intro h
                        obtain ⟨p3864, p3865, p3866, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn537 hn538 hn539 hn540 hn541]
                      show (node p3297 p3297) = (op (op p3298 (op (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn542 : ¬ c1 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))) := by
                        intro h
                        obtain ⟨p3867, p3868, p3869, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn543 : ¬ c2 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))) := by
                        intro h
                        obtain ⟨p3870, p3871, p3872, p3873, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn544 : ¬ c3 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))) := by
                        intro h
                        obtain ⟨p3874, p3875, p3876, p3877, p3878, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn545 : ¬ c4 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))) := by
                        intro h
                        obtain ⟨p3879, p3880, p3881, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn546 : ¬ c5 (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))) := by
                        intro h
                        obtain ⟨p3882, p3883, p3884, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn542 hn543 hn544 hn545 hn546]
                      show (node p3297 p3297) = (op (op p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn547 : ¬ c1 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297)))) := by
                        intro h
                        obtain ⟨p3885, p3886, p3887, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn548 : ¬ c2 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297)))) := by
                        intro h
                        obtain ⟨p3888, p3889, p3890, p3891, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn549 : ¬ c3 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297)))) := by
                        intro h
                        obtain ⟨p3892, p3893, p3894, p3895, p3896, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn550 : ¬ c4 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297)))) := by
                        intro h
                        obtain ⟨p3897, p3898, p3899, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn551 : ¬ c5 p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297)))) := by
                        intro h
                        obtain ⟨p3900, p3901, p3902, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn547 hn548 hn549 hn550 hn551]
                      show (node p3297 p3297) = (op (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))))
                      have hn552 : ¬ c1 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := by
                        intro h
                        obtain ⟨p3903, p3904, p3905, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        have w := c4_intro (node p3903 p3903) p3903 (node p3299 (node p3903 p3903))
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy553 : c2 (node p3298 (node (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) (node (node p3297 p3297) (node v2 (node p3297 p3297))))) (node (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298)))) (node (node p3297 p3298) (node (node p3297 p3297) (node p3298 (node p3299 p3298))))) := c2_intro p3298 p3297 p3299 (node v2 (node p3297 p3297))
                      rw [op_c2 hn552 hy553]
                      show (node p3297 p3297) = (node p3297 p3297)
                      rfl
          · rw [op_free hm1 hm120 hm221 hm322 hm441]
            show v0 = (op (op (node v1 v0) (op (op v1 v1) (op v0 (op v2 v0)))) (op v1 v1))
            have hn554 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p3925, p3926, p3927, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn555 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p3928, p3929, p3930, p3931, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn556 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p3932, p3933, p3934, p3935, p3936, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn557 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p3937, p3938, p3939, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn558 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p3940, p3941, p3942, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn554 hn555 hn556 hn557 hn558]
            show v0 = (op (op (node v1 v0) (op (node v1 v1) (op v0 (op v2 v0)))) (node v1 v1))
            by_cases hm559 : c1 v2 v0
            · obtain ⟨p3943, p3944, p3945, ea559, eb559⟩ := c1_elim hm559
              have e559_0 : (node p3944 p3944) = v0 := by grind
              subst e559_0
              have e559_1 : (node (node p3943 p3943) (node (node p3944 p3944) (node (node (node p3943 p3943) (node p3943 p3943)) p3945))) = v2 := by grind
              subst e559_1
              rw [op_c1 hm559]
              show (node p3944 p3944) = (op (op (node v1 (node p3944 p3944)) (op (node v1 v1) (op (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1))
              have hn560 : ¬ c1 (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)) := by
                intro h
                obtain ⟨p3967, p3968, p3969, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn561 : ¬ c2 (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)) := by
                intro h
                obtain ⟨p3970, p3971, p3972, p3973, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn562 : ¬ c3 (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)) := by
                intro h
                obtain ⟨p3974, p3975, p3976, p3977, p3978, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn563 : ¬ c4 (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)) := by
                intro h
                obtain ⟨p3979, p3980, p3981, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn564 : ¬ c5 (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)) := by
                intro h
                obtain ⟨p3982, p3983, p3984, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn560 hn561 hn562 hn563 hn564]
              show (node p3944 p3944) = (op (op (node v1 (node p3944 p3944)) (op (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1))
              have hn565 : ¬ c1 (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))) := by
                intro h
                obtain ⟨p3985, p3986, p3987, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn566 : ¬ c2 (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))) := by
                intro h
                obtain ⟨p3988, p3989, p3990, p3991, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn567 : ¬ c3 (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))) := by
                intro h
                obtain ⟨p3992, p3993, p3994, p3995, p3996, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn568 : ¬ c4 (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))) := by
                intro h
                obtain ⟨p3997, p3998, p3999, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn569 : ¬ c5 (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))) := by
                intro h
                obtain ⟨p4000, p4001, p4002, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn565 hn566 hn567 hn568 hn569]
              show (node p3944 p3944) = (op (op (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1))
              have hn570 : ¬ c1 (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)))) := by
                intro h
                obtain ⟨p4003, p4004, p4005, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn571 : ¬ c2 (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)))) := by
                intro h
                obtain ⟨p4006, p4007, p4008, p4009, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn572 : ¬ c3 (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)))) := by
                intro h
                obtain ⟨p4010, p4011, p4012, p4013, p4014, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn573 : ¬ c4 (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)))) := by
                intro h
                obtain ⟨p4015, p4016, p4017, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn574 : ¬ c5 (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943)))) := by
                intro h
                obtain ⟨p4018, p4019, p4020, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn570 hn571 hn572 hn573 hn574]
              show (node p3944 p3944) = (op (node (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1))
              have hn575 : ¬ c1 (node (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1) := by
                intro h
                obtain ⟨p4021, p4022, p4023, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn576 : ¬ c2 (node (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1) := by
                intro h
                obtain ⟨p4024, p4025, p4026, p4027, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn577 : ¬ c3 (node (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1) := by
                intro h
                obtain ⟨p4028, p4029, p4030, p4031, p4032, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy578 : c4 (node (node v1 (node p3944 p3944)) (node (node v1 v1) (node (node p3944 p3944) (node (node p3943 p3943) (node p3943 p3943))))) (node v1 v1) := c4_intro v1 p3944 (node (node p3943 p3943) (node p3943 p3943))
              rw [op_c4 hn575 hn576 hn577 hy578]
              show (node p3944 p3944) = (node p3944 p3944)
              rfl
            · by_cases hm579 : c2 v2 v0
              · obtain ⟨p4036, p4037, p4038, p4039, ea579, eb579⟩ := c2_elim hm579
                have e579_0 : (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = v0 := by grind
                subst e579_0
                have e579_1 : (node p4036 (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node (node p4037 p4037) p4039))) = v2 := by grind
                subst e579_1
                rw [op_c2 hm559 hm579]
                show (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = (op (op (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (op (node v1 v1) (op (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1))
                have hn580 : ¬ c1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037) := by
                  intro h
                  obtain ⟨p4065, p4066, p4067, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn581 : ¬ c2 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037) := by
                  intro h
                  obtain ⟨p4068, p4069, p4070, p4071, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn582 : ¬ c3 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037) := by
                  intro h
                  obtain ⟨p4072, p4073, p4074, p4075, p4076, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn583 : ¬ c4 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037) := by
                  intro h
                  obtain ⟨p4077, p4078, p4079, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn584 : ¬ c5 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037) := by
                  intro h
                  obtain ⟨p4080, p4081, p4082, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn580 hn581 hn582 hn583 hn584]
                show (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = (op (op (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (op (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1))
                have hn585 : ¬ c1 (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)) := by
                  intro h
                  obtain ⟨p4083, p4084, p4085, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn586 : ¬ c2 (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)) := by
                  intro h
                  obtain ⟨p4086, p4087, p4088, p4089, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn587 : ¬ c3 (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)) := by
                  intro h
                  obtain ⟨p4090, p4091, p4092, p4093, p4094, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn588 : ¬ c4 (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)) := by
                  intro h
                  obtain ⟨p4095, p4096, p4097, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn589 : ¬ c5 (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)) := by
                  intro h
                  obtain ⟨p4098, p4099, p4100, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn585 hn586 hn587 hn588 hn589]
                show (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = (op (op (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1))
                have hn590 : ¬ c1 (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037))) := by
                  intro h
                  obtain ⟨p4101, p4102, p4103, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn591 : ¬ c2 (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037))) := by
                  intro h
                  obtain ⟨p4104, p4105, p4106, p4107, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn592 : ¬ c3 (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037))) := by
                  intro h
                  obtain ⟨p4108, p4109, p4110, p4111, p4112, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn593 : ¬ c4 (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037))) := by
                  intro h
                  obtain ⟨p4113, p4114, p4115, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn594 : ¬ c5 (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037))) := by
                  intro h
                  obtain ⟨p4116, p4117, p4118, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn590 hn591 hn592 hn593 hn594]
                show (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = (op (node (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1))
                have hn595 : ¬ c1 (node (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4119, p4120, p4121, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn596 : ¬ c2 (node (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4122, p4123, p4124, p4125, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn597 : ¬ c3 (node (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4126, p4127, p4128, p4129, p4130, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy598 : c4 (node (node v1 (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))) (node (node v1 v1) (node (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) (node p4037 p4037)))) (node v1 v1) := c4_intro v1 (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node p4037 p4037)
                rw [op_c4 hn595 hn596 hn597 hy598]
                show (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036))))) = (node (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))) (node (node p4037 p4036) (node (node p4037 p4037) (node p4036 (node p4038 p4036)))))
                rfl
              · by_cases hm599 : c3 v2 v0
                · obtain ⟨p4134, p4135, p4136, p4137, p4138, ea599, eb599⟩ := c3_elim hm599
                  have e599_0 : (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = v0 := by grind
                  subst e599_0
                  have e599_1 : (node (node p4134 p4134) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node (node p4136 p4136) p4138))) = v2 := by grind
                  subst e599_1
                  rw [op_c3 hm559 hm579 hm599]
                  show (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = (op (op (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (op (node v1 v1) (op (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1))
                  have hn600 : ¬ c1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136) := by
                    intro h
                    obtain ⟨p4169, p4170, p4171, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn601 : ¬ c2 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136) := by
                    intro h
                    obtain ⟨p4172, p4173, p4174, p4175, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn602 : ¬ c3 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136) := by
                    intro h
                    obtain ⟨p4176, p4177, p4178, p4179, p4180, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn603 : ¬ c4 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136) := by
                    intro h
                    obtain ⟨p4181, p4182, p4183, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn604 : ¬ c5 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136) := by
                    intro h
                    obtain ⟨p4184, p4185, p4186, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn600 hn601 hn602 hn603 hn604]
                  show (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = (op (op (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (op (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1))
                  have hn605 : ¬ c1 (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)) := by
                    intro h
                    obtain ⟨p4187, p4188, p4189, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn606 : ¬ c2 (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)) := by
                    intro h
                    obtain ⟨p4190, p4191, p4192, p4193, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn607 : ¬ c3 (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)) := by
                    intro h
                    obtain ⟨p4194, p4195, p4196, p4197, p4198, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn608 : ¬ c4 (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)) := by
                    intro h
                    obtain ⟨p4199, p4200, p4201, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn609 : ¬ c5 (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)) := by
                    intro h
                    obtain ⟨p4202, p4203, p4204, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn605 hn606 hn607 hn608 hn609]
                  show (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = (op (op (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1))
                  have hn610 : ¬ c1 (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136))) := by
                    intro h
                    obtain ⟨p4205, p4206, p4207, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn611 : ¬ c2 (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136))) := by
                    intro h
                    obtain ⟨p4208, p4209, p4210, p4211, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn612 : ¬ c3 (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136))) := by
                    intro h
                    obtain ⟨p4212, p4213, p4214, p4215, p4216, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn613 : ¬ c4 (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136))) := by
                    intro h
                    obtain ⟨p4217, p4218, p4219, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn614 : ¬ c5 (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136))) := by
                    intro h
                    obtain ⟨p4220, p4221, p4222, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn610 hn611 hn612 hn613 hn614]
                  show (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = (op (node (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1))
                  have hn615 : ¬ c1 (node (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1) := by
                    intro h
                    obtain ⟨p4223, p4224, p4225, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn616 : ¬ c2 (node (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1) := by
                    intro h
                    obtain ⟨p4226, p4227, p4228, p4229, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn617 : ¬ c3 (node (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1) := by
                    intro h
                    obtain ⟨p4230, p4231, p4232, p4233, p4234, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy618 : c4 (node (node v1 (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))) (node (node v1 v1) (node (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) (node p4136 p4136)))) (node v1 v1) := c4_intro v1 (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4136 p4136)
                  rw [op_c4 hn615 hn616 hn617 hy618]
                  show (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137)))) = (node (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))) (node p4135 (node (node p4136 p4136) (node (node p4134 p4134) p4137))))
                  rfl
                · by_cases hm619 : c4 v2 v0
                  · obtain ⟨p4238, p4239, p4240, ea619, eb619⟩ := c4_elim hm619
                    have e619_0 : (node p4238 p4238) = v0 := by grind
                    subst e619_0
                    have e619_1 : (node (node p4238 (node p4239 p4239)) (node (node p4238 p4238) (node (node p4239 p4239) p4240))) = v2 := by grind
                    subst e619_1
                    rw [op_c4 hm559 hm579 hm599 hm619]
                    show (node p4238 p4238) = (op (op (node v1 (node p4238 p4238)) (op (node v1 v1) (op (node p4238 p4238) (node p4239 p4239)))) (node v1 v1))
                    have hn620 : ¬ c1 (node p4238 p4238) (node p4239 p4239) := by
                      intro h
                      obtain ⟨p4274, p4275, p4276, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn621 : ¬ c2 (node p4238 p4238) (node p4239 p4239) := by
                      intro h
                      obtain ⟨p4277, p4278, p4279, p4280, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn622 : ¬ c3 (node p4238 p4238) (node p4239 p4239) := by
                      intro h
                      obtain ⟨p4281, p4282, p4283, p4284, p4285, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn623 : ¬ c4 (node p4238 p4238) (node p4239 p4239) := by
                      intro h
                      obtain ⟨p4286, p4287, p4288, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn624 : ¬ c5 (node p4238 p4238) (node p4239 p4239) := by
                      intro h
                      obtain ⟨p4289, p4290, p4291, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn620 hn621 hn622 hn623 hn624]
                    show (node p4238 p4238) = (op (op (node v1 (node p4238 p4238)) (op (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1))
                    have hn625 : ¬ c1 (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)) := by
                      intro h
                      obtain ⟨p4292, p4293, p4294, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn626 : ¬ c2 (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)) := by
                      intro h
                      obtain ⟨p4295, p4296, p4297, p4298, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn627 : ¬ c3 (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)) := by
                      intro h
                      obtain ⟨p4299, p4300, p4301, p4302, p4303, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn628 : ¬ c4 (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)) := by
                      intro h
                      obtain ⟨p4304, p4305, p4306, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn629 : ¬ c5 (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)) := by
                      intro h
                      obtain ⟨p4307, p4308, p4309, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn625 hn626 hn627 hn628 hn629]
                    show (node p4238 p4238) = (op (op (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1))
                    have hn630 : ¬ c1 (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239))) := by
                      intro h
                      obtain ⟨p4310, p4311, p4312, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn631 : ¬ c2 (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239))) := by
                      intro h
                      obtain ⟨p4313, p4314, p4315, p4316, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn632 : ¬ c3 (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239))) := by
                      intro h
                      obtain ⟨p4317, p4318, p4319, p4320, p4321, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn633 : ¬ c4 (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239))) := by
                      intro h
                      obtain ⟨p4322, p4323, p4324, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn634 : ¬ c5 (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239))) := by
                      intro h
                      obtain ⟨p4325, p4326, p4327, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn630 hn631 hn632 hn633 hn634]
                    show (node p4238 p4238) = (op (node (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1))
                    have hn635 : ¬ c1 (node (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4328, p4329, p4330, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn636 : ¬ c2 (node (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4331, p4332, p4333, p4334, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn637 : ¬ c3 (node (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1) := by
                      intro h
                      obtain ⟨p4335, p4336, p4337, p4338, p4339, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy638 : c4 (node (node v1 (node p4238 p4238)) (node (node v1 v1) (node (node p4238 p4238) (node p4239 p4239)))) (node v1 v1) := c4_intro v1 p4238 (node p4239 p4239)
                    rw [op_c4 hn635 hn636 hn637 hy638]
                    show (node p4238 p4238) = (node p4238 p4238)
                    rfl
                  · by_cases hm639 : c5 v2 v0
                    · obtain ⟨p4343, p4344, p4345, ea639, eb639⟩ := c5_elim hm639
                      have e639_0 : (node p4343 p4343) = v0 := by grind
                      subst e639_0
                      have e639_1 : (node (node p4343 p4344) (node (node p4343 p4343) (node p4344 (node p4345 p4344)))) = v2 := by grind
                      subst e639_1
                      rw [op_c5 hm559 hm579 hm599 hm619 hm639]
                      show (node p4343 p4343) = (op (op (node v1 (node p4343 p4343)) (op (node v1 v1) (op (node p4343 p4343) p4344))) (node v1 v1))
                      have hn640 : ¬ c1 (node p4343 p4343) p4344 := by
                        intro h
                        obtain ⟨p4382, p4383, p4384, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn641 : ¬ c2 (node p4343 p4343) p4344 := by
                        intro h
                        obtain ⟨p4385, p4386, p4387, p4388, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn642 : ¬ c3 (node p4343 p4343) p4344 := by
                        intro h
                        obtain ⟨p4389, p4390, p4391, p4392, p4393, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn643 : ¬ c4 (node p4343 p4343) p4344 := by
                        intro h
                        obtain ⟨p4394, p4395, p4396, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn644 : ¬ c5 (node p4343 p4343) p4344 := by
                        intro h
                        obtain ⟨p4397, p4398, p4399, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn640 hn641 hn642 hn643 hn644]
                      show (node p4343 p4343) = (op (op (node v1 (node p4343 p4343)) (op (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1))
                      have hn645 : ¬ c1 (node v1 v1) (node (node p4343 p4343) p4344) := by
                        intro h
                        obtain ⟨p4400, p4401, p4402, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn646 : ¬ c2 (node v1 v1) (node (node p4343 p4343) p4344) := by
                        intro h
                        obtain ⟨p4403, p4404, p4405, p4406, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn647 : ¬ c3 (node v1 v1) (node (node p4343 p4343) p4344) := by
                        intro h
                        obtain ⟨p4407, p4408, p4409, p4410, p4411, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn648 : ¬ c4 (node v1 v1) (node (node p4343 p4343) p4344) := by
                        intro h
                        obtain ⟨p4412, p4413, p4414, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn649 : ¬ c5 (node v1 v1) (node (node p4343 p4343) p4344) := by
                        intro h
                        obtain ⟨p4415, p4416, p4417, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn645 hn646 hn647 hn648 hn649]
                      show (node p4343 p4343) = (op (op (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1))
                      have hn650 : ¬ c1 (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344)) := by
                        intro h
                        obtain ⟨p4418, p4419, p4420, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn651 : ¬ c2 (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344)) := by
                        intro h
                        obtain ⟨p4421, p4422, p4423, p4424, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn652 : ¬ c3 (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344)) := by
                        intro h
                        obtain ⟨p4425, p4426, p4427, p4428, p4429, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn653 : ¬ c4 (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344)) := by
                        intro h
                        obtain ⟨p4430, p4431, p4432, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn654 : ¬ c5 (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344)) := by
                        intro h
                        obtain ⟨p4433, p4434, p4435, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn650 hn651 hn652 hn653 hn654]
                      show (node p4343 p4343) = (op (node (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1))
                      have hn655 : ¬ c1 (node (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4436, p4437, p4438, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn656 : ¬ c2 (node (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4439, p4440, p4441, p4442, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn657 : ¬ c3 (node (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4443, p4444, p4445, p4446, p4447, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy658 : c4 (node (node v1 (node p4343 p4343)) (node (node v1 v1) (node (node p4343 p4343) p4344))) (node v1 v1) := c4_intro v1 p4343 p4344
                      rw [op_c4 hn655 hn656 hn657 hy658]
                      show (node p4343 p4343) = (node p4343 p4343)
                      rfl
                    · rw [op_free hm559 hm579 hm599 hm619 hm639]
                      show v0 = (op (op (node v1 v0) (op (node v1 v1) (op v0 (node v2 v0)))) (node v1 v1))
                      have hn659 : ¬ c1 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4451, p4452, p4453, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn660 : ¬ c2 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4454, p4455, p4456, p4457, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn661 : ¬ c3 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4458, p4459, p4460, p4461, p4462, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn662 : ¬ c4 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4463, p4464, p4465, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn663 : ¬ c5 v0 (node v2 v0) := by
                        intro h
                        obtain ⟨p4466, p4467, p4468, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn659 hn660 hn661 hn662 hn663]
                      show v0 = (op (op (node v1 v0) (op (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn664 : ¬ c1 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4469, p4470, p4471, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn665 : ¬ c2 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4472, p4473, p4474, p4475, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn666 : ¬ c3 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4476, p4477, p4478, p4479, p4480, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn667 : ¬ c4 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4481, p4482, p4483, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn668 : ¬ c5 (node v1 v1) (node v0 (node v2 v0)) := by
                        intro h
                        obtain ⟨p4484, p4485, p4486, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn664 hn665 hn666 hn667 hn668]
                      show v0 = (op (op (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn669 : ¬ c1 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4487, p4488, p4489, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn670 : ¬ c2 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4490, p4491, p4492, p4493, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn671 : ¬ c3 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4494, p4495, p4496, p4497, p4498, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn672 : ¬ c4 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4499, p4500, p4501, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn673 : ¬ c5 (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))) := by
                        intro h
                        obtain ⟨p4502, p4503, p4504, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn669 hn670 hn671 hn672 hn673]
                      show v0 = (op (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1))
                      have hn674 : ¬ c1 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4505, p4506, p4507, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn675 : ¬ c2 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4508, p4509, p4510, p4511, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn676 : ¬ c3 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := by
                        intro h
                        obtain ⟨p4512, p4513, p4514, p4515, p4516, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm677 : c4 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1)
                      · obtain ⟨p4517, p4518, p4519, ea677, eb677⟩ := c4_elim hm677
                        have e677_0 : (node p4518 p4518) = v0 := by grind
                        subst e677_0
                        have e677_1 : v1 = p4517 := by grind
                        subst e677_1
                        have e677_2 : (node v2 (node p4518 p4518)) = p4519 := by grind
                        subst e677_2
                        rw [op_c4 hn674 hn675 hn676 hm677]
                        show (node p4518 p4518) = (node p4518 p4518)
                        rfl
                      · have hy678 : c5 (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node v1 v1) := c5_intro v1 v0 v2
                        rw [op_c5 hn674 hn675 hn676 hm677 hy678]
                        show v0 = v0
                        rfl

end MDLab.TermModel.Ac8ad5fb97a

#print axioms MDLab.TermModel.Ac8ad5fb97a.law
