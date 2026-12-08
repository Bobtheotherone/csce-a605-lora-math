/-!
# A term model for  x = ((y*((x*x)*((w*y)*z)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A0bec1f0662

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

/-- rule 1:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c1_intro (X0 X1 : Tr) : c1 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else if c2 a b then (l (l (l (l (r a))))) else if c3 a b then (l (l (r (r a)))) else if c4 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l a) (l a)) (r (l (l (r (r a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (r a))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (r (r a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v1) v3))) v1) v1) := by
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
    obtain ⟨p1002, p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v0 v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 v1) v3))) v1) v1)
  by_cases hm5 : c1 v2 v1
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v1 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (op (node v0 v0) (op (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
    by_cases hm6 : c1 (node (node p1013 p1013) p1014) v3
    · obtain ⟨p1017, p1018, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) = v3 := by grind
      subst e6_0
      have e6_1 : (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) = p1014 := by grind
      subst e6_1
      have e6_2 : (node p1013 p1013) = p1017 := by grind
      subst e6_2
      rw [op_c1 hm6]
      show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (op (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))))
      have hn7 : ¬ c1 (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1021, p1022, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))))
      have hn11 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1034, p1035, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (op (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))))
      have hn15 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1053, p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show v0 = (op (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))))
      have hn19 : ¬ c1 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c3 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy22 : c4 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node v0 v0) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) := c4_intro (node p1013 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) v0 (node (node (node p1013 p1013) (node p1013 p1013)) p1018)
      rw [op_c4 hn19 hn20 hn21 hy22]
      show v0 = v0
      rfl
    · by_cases hm23 : c2 (node (node p1013 p1013) p1014) v3
      · obtain ⟨p1073, p1074, p1075, p1076, ea23, eb23⟩ := c2_elim hm23
        have e23_0 : (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)) = v3 := by grind
        subst e23_0
        have e23_1 : (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)) = p1014 := by grind
        subst e23_1
        have e23_2 : (node p1013 p1013) = p1073 := by grind
        subst e23_2
        rw [op_c2 hm6 hm23]
        show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (op (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))))
        have hn24 : ¬ c1 (node v0 v0) p1074 := by
          intro h
          obtain ⟨p1083, p1084, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c2 (node v0 v0) p1074 := by
          intro h
          obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c3 (node v0 v0) p1074 := by
          intro h
          obtain ⟨p1089, p1090, p1091, p1092, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c4 (node v0 v0) p1074 := by
          intro h
          obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn24 hn25 hn26 hn27]
        show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))))
        have hn28 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074) := by
          intro h
          obtain ⟨p1096, p1097, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074) := by
          intro h
          obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074) := by
          intro h
          obtain ⟨p1102, p1103, p1104, p1105, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074) := by
          intro h
          obtain ⟨p1106, p1107, p1108, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn28 hn29 hn30 hn31]
        show v0 = (op (op (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))))
        have hn32 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1109, p1110, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1115, p1116, p1117, p1118, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1119, p1120, p1121, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35]
        show v0 = (op (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))))
        have hn36 : ¬ c1 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1122, p1123, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1124, p1125, p1126, p1127, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c3 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := by
          intro h
          obtain ⟨p1128, p1129, p1130, p1131, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy39 : c4 (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) (node (node v0 v0) p1074)) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) := c4_intro (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075)))) (node (node p1013 p1013) (node (node (node (node p1074 p1074) p1075) (node (node (node p1013 p1013) (node p1013 p1013)) p1076)) (node (node p1074 p1074) p1075))))) v0 p1074
        rw [op_c4 hn36 hn37 hn38 hy39]
        show v0 = v0
        rfl
      · by_cases hm40 : c3 (node (node p1013 p1013) p1014) v3
        · obtain ⟨p1135, p1136, p1137, p1138, ea40, eb40⟩ := c3_elim hm40
          have e40_0 : (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))) = v3 := by grind
          subst e40_0
          have e40_1 : (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))) = p1014 := by grind
          subst e40_1
          have e40_2 : (node p1013 p1013) = p1135 := by grind
          subst e40_2
          rw [op_c3 hm6 hm23 hm40]
          show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (op (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))))
          have hn41 : ¬ c1 (node v0 v0) p1137 := by
            intro h
            obtain ⟨p1149, p1150, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 (node v0 v0) p1137 := by
            intro h
            obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c3 (node v0 v0) p1137 := by
            intro h
            obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c4 (node v0 v0) p1137 := by
            intro h
            obtain ⟨p1159, p1160, p1161, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn41 hn42 hn43 hn44]
          show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))))
          have hn45 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137) := by
            intro h
            obtain ⟨p1162, p1163, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137) := by
            intro h
            obtain ⟨p1164, p1165, p1166, p1167, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137) := by
            intro h
            obtain ⟨p1168, p1169, p1170, p1171, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137) := by
            intro h
            obtain ⟨p1172, p1173, p1174, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48]
          show v0 = (op (op (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))))
          have hn49 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1175, p1176, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1181, p1182, p1183, p1184, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50 hn51 hn52]
          show v0 = (op (node (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))))
          have hn53 : ¬ c1 (node (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1188, p1189, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 (node (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 (node (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := by
            intro h
            obtain ⟨p1194, p1195, p1196, p1197, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy56 : c4 (node (node (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) (node (node v0 v0) p1137)) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))))) (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) := c4_intro (node p1013 (node (node (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138)))))) (node (node p1013 p1013) (node p1136 (node (node p1137 p1137) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1136 p1136) p1138))))))) v0 p1137
          rw [op_c4 hn53 hn54 hn55 hy56]
          show v0 = v0
          rfl
        · by_cases hm57 : c4 (node (node p1013 p1013) p1014) v3
          · obtain ⟨p1201, p1202, p1203, ea57, eb57⟩ := c4_elim hm57
            have e57_0 : (node (node p1202 p1202) p1203) = v3 := by grind
            subst e57_0
            have e57_1 : (node (node p1202 p1202) p1203) = p1013 := by grind
            subst e57_1
            have e57_2 : (node (node p1202 p1202) p1203) = p1014 := by grind
            subst e57_2
            have e57_3 : (node (node p1202 p1202) p1203) = p1201 := by grind
            subst e57_3
            rw [op_c4 hm6 hm23 hm40 hm57]
            show v0 = (op (op (op (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (op (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))))
            have hn58 : ¬ c1 (node v0 v0) p1202 := by
              intro h
              obtain ⟨p1217, p1218, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn59 : ¬ c2 (node v0 v0) p1202 := by
              intro h
              obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn60 : ¬ c3 (node v0 v0) p1202 := by
              intro h
              obtain ⟨p1223, p1224, p1225, p1226, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn61 : ¬ c4 (node v0 v0) p1202 := by
              intro h
              obtain ⟨p1227, p1228, p1229, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn58 hn59 hn60 hn61]
            show v0 = (op (op (op (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))))
            have hn62 : ¬ c1 (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202) := by
              intro h
              obtain ⟨p1230, p1231, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn63 : ¬ c2 (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202) := by
              intro h
              obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn64 : ¬ c3 (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202) := by
              intro h
              obtain ⟨p1236, p1237, p1238, p1239, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn65 : ¬ c4 (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202) := by
              intro h
              obtain ⟨p1240, p1241, p1242, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn62 hn63 hn64 hn65]
            show v0 = (op (op (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))))
            have hn66 : ¬ c1 (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1243, p1244, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn67 : ¬ c2 (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1245, p1246, p1247, p1248, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn68 : ¬ c3 (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c4 (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn66 hn67 hn68 hn69]
            show v0 = (op (node (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))))
            have hn70 : ¬ c1 (node (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1256, p1257, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c2 (node (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1258, p1259, p1260, p1261, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c3 (node (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := by
              intro h
              obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy73 : c4 (node (node (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) (node (node v0 v0) p1202)) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))))) (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) := c4_intro (node (node (node p1202 p1202) p1203) (node (node (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203))) (node (node (node (node p1202 p1202) p1203) (node (node p1202 p1202) p1203)) (node (node p1202 p1202) p1203)))) v0 p1202
            rw [op_c4 hn70 hn71 hn72 hy73]
            show v0 = v0
            rfl
          · rw [op_free hm6 hm23 hm40 hm57]
            show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (op (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
            have hn74 : ¬ c1 (node v0 v0) (node (node (node p1013 p1013) p1014) v3) := by
              intro h
              obtain ⟨p1269, p1270, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c2 (node v0 v0) (node (node (node p1013 p1013) p1014) v3) := by
              intro h
              obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c3 (node v0 v0) (node (node (node p1013 p1013) p1014) v3) := by
              intro h
              obtain ⟨p1275, p1276, p1277, p1278, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c4 (node v0 v0) (node (node (node p1013 p1013) p1014) v3) := by
              intro h
              obtain ⟨p1279, p1280, p1281, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn74 hn75 hn76 hn77]
            show v0 = (op (op (op (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
            have hn78 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3)) := by
              intro h
              obtain ⟨p1282, p1283, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3)) := by
              intro h
              obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3)) := by
              intro h
              obtain ⟨p1288, p1289, p1290, p1291, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3)) := by
              intro h
              obtain ⟨p1292, p1293, p1294, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn78 hn79 hn80 hn81]
            show v0 = (op (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
            have hn82 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1295, p1296, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn83 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1305, p1306, p1307, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn82 hn83 hn84 hn85]
            show v0 = (op (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
            have hn86 : ¬ c1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1308, p1309, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c2 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn88 : ¬ c3 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy89 : c4 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node v0 v0) (node (node (node p1013 p1013) p1014) v3))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := c4_intro (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) v0 (node (node (node p1013 p1013) p1014) v3)
            rw [op_c4 hn86 hn87 hn88 hy89]
            show v0 = v0
            rfl
  · by_cases hm90 : c2 v2 v1
    · obtain ⟨p1321, p1322, p1323, p1324, ea90, eb90⟩ := c2_elim hm90
      have e90_0 : (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = v1 := by grind
      subst e90_0
      have e90_1 : (node p1321 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) = v2 := by grind
      subst e90_1
      rw [op_c2 hm5 hm90]
      show v0 = (op (op (op (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (op (node v0 v0) (op p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)))
      by_cases hm91 : c1 p1322 v3
      · obtain ⟨p1331, p1332, ea91, eb91⟩ := c1_elim hm91
        have e91_0 : (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) = v3 := by grind
        subst e91_0
        have e91_1 : (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = p1322 := by grind
        subst e91_1
        rw [op_c1 hm91]
        show v0 = (op (op (op (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (op (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)))
        have hn92 : ¬ c1 (node v0 v0) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1337, p1338, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c2 (node v0 v0) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1339, p1340, p1341, p1342, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c3 (node v0 v0) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c4 (node v0 v0) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1347, p1348, p1349, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn92 hn93 hn94 hn95]
        show v0 = (op (op (op (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)))
        have hn96 : ¬ c1 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1350, p1351, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c2 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c3 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm99 : c4 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))
        · obtain ⟨p1360, p1361, p1362, ea99, eb99⟩ := c4_elim hm99
          have e99_0 : (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = v0 := by grind
          subst e99_0
          have e99_1 : (node (node p1331 p1331) p1332) = p1323 := by grind
          subst e99_1
          have e99_2 : (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) = p1360 := by grind
          subst e99_2
          have e99_3 : p1321 = p1361 := by grind
          subst e99_3
          have e99_4 : p1324 = p1362 := by grind
          subst e99_4
          rw [op_c4 hn96 hn97 hn98 hm99]
          show (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = (op (op p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))))
          have hn100 : ¬ c1 p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := by
            intro h
            obtain ⟨p1368, p1369, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c2 p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := by
            intro h
            obtain ⟨p1370, p1371, p1372, p1373, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c3 p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := by
            intro h
            obtain ⟨p1374, p1375, p1376, p1377, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn103 : ¬ c4 p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := by
            intro h
            obtain ⟨p1378, p1379, p1380, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn100 hn101 hn102 hn103]
          show (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = (op (node p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))))
          have hn104 : ¬ c1 (node p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := by
            intro h
            obtain ⟨p1381, p1382, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy105 : c2 (node p1321 (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332)) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node (node p1331 p1331) p1332))) := c2_intro p1321 (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node p1331 p1331) p1332) p1324
          rw [op_c2 hn104 hy105]
          show (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))
          rfl
        · rw [op_free hn96 hn97 hn98 hm99]
          show v0 = (op (op (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)))
          have hn106 : ¬ c1 (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1387, p1388, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c2 (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1389, p1390, p1391, p1392, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c3 (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1393, p1394, p1395, p1396, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c4 (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn106 hn107 hn108 hn109]
          show v0 = (op (node (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)))
          have hn110 : ¬ c1 (node (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1400, p1401, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c2 (node (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1402, p1403, p1404, p1405, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c3 (node (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := by
            intro h
            obtain ⟨p1406, p1407, p1408, p1409, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy113 : c4 (node (node (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) (node (node v0 v0) (node (node p1331 p1331) p1332))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323))) (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) := c4_intro (node (node (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) p1323)) v0 (node (node p1331 p1331) p1332)
          rw [op_c4 hn110 hn111 hn112 hy113]
          show v0 = v0
          rfl
      · by_cases hm114 : c2 p1322 v3
        · obtain ⟨p1413, p1414, p1415, p1416, ea114, eb114⟩ := c2_elim hm114
          have e114_0 : (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)) = v3 := by grind
          subst e114_0
          have e114_1 : (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) = p1322 := by grind
          subst e114_1
          rw [op_c2 hm91 hm114]
          show v0 = (op (op (op (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (op (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)))
          have hn115 : ¬ c1 (node v0 v0) p1414 := by
            intro h
            obtain ⟨p1425, p1426, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 (node v0 v0) p1414 := by
            intro h
            obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 (node v0 v0) p1414 := by
            intro h
            obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c4 (node v0 v0) p1414 := by
            intro h
            obtain ⟨p1435, p1436, p1437, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn115 hn116 hn117 hn118]
          show v0 = (op (op (op (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)))
          have hn119 : ¬ c1 (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414) := by
            intro h
            obtain ⟨p1438, p1439, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414) := by
            intro h
            obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414) := by
            intro h
            obtain ⟨p1444, p1445, p1446, p1447, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm122 : c4 (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)
          · obtain ⟨p1448, p1449, p1450, ea122, eb122⟩ := c4_elim hm122
            have e122_0 : (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) = v0 := by grind
            subst e122_0
            have e122_1 : p1323 = p1414 := by grind
            subst e122_1
            have e122_2 : (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) = p1448 := by grind
            subst e122_2
            have e122_3 : p1321 = p1449 := by grind
            subst e122_3
            have e122_4 : p1324 = p1450 := by grind
            subst e122_4
            rw [op_c4 hn119 hn120 hn121 hm122]
            show (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) = (op (op p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)))
            have hn123 : ¬ c1 p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1458, p1459, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn124 : ¬ c2 p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1460, p1461, p1462, p1463, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c3 p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1464, p1465, p1466, p1467, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c4 p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1468, p1469, p1470, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn123 hn124 hn125 hn126]
            show (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) = (op (node p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)))
            have hn127 : ¬ c1 (node p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1471, p1472, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy128 : c2 (node p1321 (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))) p1323)) := c2_intro p1321 (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) p1323 p1324
            rw [op_c2 hn127 hy128]
            show (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415))) = (node p1413 (node (node (node (node p1323 p1323) p1415) (node (node p1413 p1413) p1416)) (node (node p1323 p1323) p1415)))
            rfl
          · rw [op_free hn119 hn120 hn121 hm122]
            show v0 = (op (op (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)))
            have hn129 : ¬ c1 (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1477, p1478, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c2 (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn131 : ¬ c3 (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn132 : ¬ c4 (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn129 hn130 hn131 hn132]
            show v0 = (op (node (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)))
            have hn133 : ¬ c1 (node (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1490, p1491, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn134 : ¬ c2 (node (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c3 (node (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := by
              intro h
              obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy136 : c4 (node (node (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) (node (node v0 v0) p1414)) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323))) (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) := c4_intro (node (node (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415))) (node p1413 (node (node (node (node p1414 p1414) p1415) (node (node p1413 p1413) p1416)) (node (node p1414 p1414) p1415)))) p1323)) v0 p1414
            rw [op_c4 hn133 hn134 hn135 hy136]
            show v0 = v0
            rfl
        · by_cases hm137 : c3 p1322 v3
          · obtain ⟨p1503, p1504, p1505, p1506, ea137, eb137⟩ := c3_elim hm137
            have e137_0 : (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))) = v3 := by grind
            subst e137_0
            have e137_1 : (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) = p1322 := by grind
            subst e137_1
            rw [op_c3 hm91 hm114 hm137]
            show v0 = (op (op (op (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (op (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
            have hn138 : ¬ c1 (node v0 v0) p1505 := by
              intro h
              obtain ⟨p1519, p1520, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c2 (node v0 v0) p1505 := by
              intro h
              obtain ⟨p1521, p1522, p1523, p1524, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c3 (node v0 v0) p1505 := by
              intro h
              obtain ⟨p1525, p1526, p1527, p1528, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c4 (node v0 v0) p1505 := by
              intro h
              obtain ⟨p1529, p1530, p1531, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn138 hn139 hn140 hn141]
            show v0 = (op (op (op (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
            have hn142 : ¬ c1 (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505) := by
              intro h
              obtain ⟨p1532, p1533, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c2 (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505) := by
              intro h
              obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c3 (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505) := by
              intro h
              obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm145 : c4 (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)
            · obtain ⟨p1542, p1543, p1544, ea145, eb145⟩ := c4_elim hm145
              have e145_0 : (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) = v0 := by grind
              subst e145_0
              have e145_1 : p1323 = p1505 := by grind
              subst e145_1
              have e145_2 : (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) = p1542 := by grind
              subst e145_2
              have e145_3 : p1321 = p1543 := by grind
              subst e145_3
              have e145_4 : p1324 = p1544 := by grind
              subst e145_4
              rw [op_c4 hn142 hn143 hn144 hm145]
              show (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) = (op (op p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
              have hn146 : ¬ c1 p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1556, p1557, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn147 : ¬ c2 p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1558, p1559, p1560, p1561, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c3 p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1562, p1563, p1564, p1565, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn149 : ¬ c4 p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1566, p1567, p1568, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn146 hn147 hn148 hn149]
              show (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) = (op (node p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
              have hn150 : ¬ c1 (node p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1569, p1570, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy151 : c2 (node p1321 (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := c2_intro p1321 (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) p1323 p1324
              rw [op_c2 hn150 hy151]
              show (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) = (node p1503 (node p1504 (node (node p1323 p1323) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))
              rfl
            · rw [op_free hn142 hn143 hn144 hm145]
              show v0 = (op (op (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
              have hn152 : ¬ c1 (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1575, p1576, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn153 : ¬ c2 (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1577, p1578, p1579, p1580, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn154 : ¬ c3 (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1581, p1582, p1583, p1584, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn155 : ¬ c4 (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1585, p1586, p1587, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn152 hn153 hn154 hn155]
              show v0 = (op (node (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)))
              have hn156 : ¬ c1 (node (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1588, p1589, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn157 : ¬ c2 (node (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1590, p1591, p1592, p1593, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn158 : ¬ c3 (node (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := by
                intro h
                obtain ⟨p1594, p1595, p1596, p1597, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy159 : c4 (node (node (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) (node (node v0 v0) p1505)) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323))) (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) := c4_intro (node (node (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506))))) (node p1503 (node p1504 (node (node p1505 p1505) (node (node p1503 p1503) (node (node p1504 p1504) p1506)))))) p1323)) v0 p1505
              rw [op_c4 hn156 hn157 hn158 hy159]
              show v0 = v0
              rfl
          · by_cases hm160 : c4 p1322 v3
            · obtain ⟨p1601, p1602, p1603, ea160, eb160⟩ := c4_elim hm160
              have e160_0 : (node (node v3 (node (node p1602 p1602) p1603)) v3) = p1322 := by grind
              subst e160_0
              have e160_1 : v3 = p1601 := by grind
              subst e160_1
              rw [op_c4 hm91 hm114 hm137 hm160]
              show v0 = (op (op (op (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (op (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)))
              have hn161 : ¬ c1 (node v0 v0) p1602 := by
                intro h
                obtain ⟨p1619, p1620, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn162 : ¬ c2 (node v0 v0) p1602 := by
                intro h
                obtain ⟨p1621, p1622, p1623, p1624, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn163 : ¬ c3 (node v0 v0) p1602 := by
                intro h
                obtain ⟨p1625, p1626, p1627, p1628, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn164 : ¬ c4 (node v0 v0) p1602 := by
                intro h
                obtain ⟨p1629, p1630, p1631, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn161 hn162 hn163 hn164]
              show v0 = (op (op (op (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)))
              have hn165 : ¬ c1 (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602) := by
                intro h
                obtain ⟨p1632, p1633, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn166 : ¬ c2 (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602) := by
                intro h
                obtain ⟨p1634, p1635, p1636, p1637, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn167 : ¬ c3 (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602) := by
                intro h
                obtain ⟨p1638, p1639, p1640, p1641, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm168 : c4 (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)
              · obtain ⟨p1642, p1643, p1644, ea168, eb168⟩ := c4_elim hm168
                have e168_0 : (node (node v3 (node (node p1323 p1323) p1603)) v3) = v0 := by grind
                subst e168_0
                have e168_1 : p1323 = p1602 := by grind
                subst e168_1
                have e168_2 : (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) = p1642 := by grind
                subst e168_2
                have e168_3 : p1321 = p1643 := by grind
                subst e168_3
                have e168_4 : p1324 = p1644 := by grind
                subst e168_4
                rw [op_c4 hn165 hn166 hn167 hm168]
                show (node (node v3 (node (node p1323 p1323) p1603)) v3) = (op (op p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)))
                have hn169 : ¬ c1 p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1660, p1661, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn170 : ¬ c2 p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1662, p1663, p1664, p1665, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn171 : ¬ c3 p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1666, p1667, p1668, p1669, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn172 : ¬ c4 p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn169 hn170 hn171 hn172]
                show (node (node v3 (node (node p1323 p1323) p1603)) v3) = (op (node p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)))
                have hn173 : ¬ c1 (node p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1673, p1674, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy174 : c2 (node p1321 (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1323 p1323) p1603)) v3) (node (node v3 (node (node p1323 p1323) p1603)) v3)) p1323)) := c2_intro p1321 (node (node v3 (node (node p1323 p1323) p1603)) v3) p1323 p1324
                rw [op_c2 hn173 hy174]
                show (node (node v3 (node (node p1323 p1323) p1603)) v3) = (node (node v3 (node (node p1323 p1323) p1603)) v3)
                rfl
              · rw [op_free hn165 hn166 hn167 hm168]
                show v0 = (op (op (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)))
                have hn175 : ¬ c1 (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1679, p1680, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn176 : ¬ c2 (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1681, p1682, p1683, p1684, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn177 : ¬ c3 (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1685, p1686, p1687, p1688, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn178 : ¬ c4 (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1689, p1690, p1691, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn175 hn176 hn177 hn178]
                show v0 = (op (node (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)))
                have hn179 : ¬ c1 (node (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1692, p1693, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn180 : ¬ c2 (node (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn181 : ¬ c3 (node (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := by
                  intro h
                  obtain ⟨p1698, p1699, p1700, p1701, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy182 : c4 (node (node (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) (node (node v0 v0) p1602)) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323))) (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) := c4_intro (node (node (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node v3 (node (node p1602 p1602) p1603)) v3) (node (node v3 (node (node p1602 p1602) p1603)) v3)) p1323)) v0 p1602
                rw [op_c4 hn179 hn180 hn181 hy182]
                show v0 = v0
                rfl
            · rw [op_free hm91 hm114 hm137 hm160]
              show v0 = (op (op (op (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (op (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)))
              have hn183 : ¬ c1 (node v0 v0) (node p1322 v3) := by
                intro h
                obtain ⟨p1705, p1706, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn184 : ¬ c2 (node v0 v0) (node p1322 v3) := by
                intro h
                obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn185 : ¬ c3 (node v0 v0) (node p1322 v3) := by
                intro h
                obtain ⟨p1711, p1712, p1713, p1714, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c4 (node v0 v0) (node p1322 v3) := by
                intro h
                obtain ⟨p1715, p1716, p1717, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn183 hn184 hn185 hn186]
              show v0 = (op (op (op (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)))
              have hn187 : ¬ c1 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3)) := by
                intro h
                obtain ⟨p1718, p1719, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c2 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3)) := by
                intro h
                obtain ⟨p1720, p1721, p1722, p1723, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c3 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3)) := by
                intro h
                obtain ⟨p1724, p1725, p1726, p1727, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm190 : c4 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))
              · obtain ⟨p1728, p1729, p1730, ea190, eb190⟩ := c4_elim hm190
                have e190_0 : p1322 = v0 := by grind
                subst e190_0
                have e190_1 : (node p1322 v3) = p1323 := by grind
                subst e190_1
                have e190_2 : (node (node p1322 p1322) (node p1322 v3)) = p1728 := by grind
                subst e190_2
                have e190_3 : p1321 = p1729 := by grind
                subst e190_3
                have e190_4 : p1324 = p1730 := by grind
                subst e190_4
                rw [op_c4 hn187 hn188 hn189 hm190]
                show p1322 = (op (op p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3)))) (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))))
                have hn191 : ¬ c1 p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := by
                  intro h
                  obtain ⟨p1749, p1750, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn192 : ¬ c2 p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := by
                  intro h
                  obtain ⟨p1751, p1752, p1753, p1754, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn193 : ¬ c3 p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := by
                  intro h
                  obtain ⟨p1755, p1756, p1757, p1758, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn194 : ¬ c4 p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := by
                  intro h
                  obtain ⟨p1759, p1760, p1761, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn191 hn192 hn193 hn194]
                show p1322 = (op (node p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3)))) (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))))
                have hn195 : ¬ c1 (node p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3)))) (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := by
                  intro h
                  obtain ⟨p1762, p1763, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy196 : c2 (node p1321 (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3)))) (node (node (node (node p1322 p1322) (node p1322 v3)) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) (node p1322 v3))) := c2_intro p1321 p1322 (node p1322 v3) p1324
                rw [op_c2 hn195 hy196]
                show p1322 = p1322
                rfl
              · rw [op_free hn187 hn188 hn189 hm190]
                show v0 = (op (op (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)))
                have hn197 : ¬ c1 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1768, p1769, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn198 : ¬ c2 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1770, p1771, p1772, p1773, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn199 : ¬ c3 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1774, p1775, p1776, p1777, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn200 : ¬ c4 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1778, p1779, p1780, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn197 hn198 hn199 hn200]
                show v0 = (op (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)))
                have hn201 : ¬ c1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1781, p1782, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn202 : ¬ c2 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1783, p1784, p1785, p1786, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn203 : ¬ c3 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := by
                  intro h
                  obtain ⟨p1787, p1788, p1789, p1790, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy204 : c4 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node v0 v0) (node p1322 v3))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) := c4_intro (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) v0 (node p1322 v3)
                rw [op_c4 hn201 hn202 hn203 hy204]
                show v0 = v0
                rfl
    · by_cases hm205 : c3 v2 v1
      · obtain ⟨p1794, p1795, p1796, p1797, ea205, eb205⟩ := c3_elim hm205
        have e205_0 : (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) = v1 := by grind
        subst e205_0
        have e205_1 : (node p1794 (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) = v2 := by grind
        subst e205_1
        rw [op_c3 hm5 hm90 hm205]
        show v0 = (op (op (op (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) (op p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
        by_cases hm206 : c1 p1796 v3
        · obtain ⟨p1808, p1809, ea206, eb206⟩ := c1_elim hm206
          have e206_0 : (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))) = v3 := by grind
          subst e206_0
          have e206_1 : (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) = p1796 := by grind
          subst e206_1
          rw [op_c1 hm206]
          show v0 = (op (op (op (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
          have hn207 : ¬ c1 (node v0 v0) (node (node p1808 p1808) p1809) := by
            intro h
            obtain ⟨p1818, p1819, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn208 : ¬ c2 (node v0 v0) (node (node p1808 p1808) p1809) := by
            intro h
            obtain ⟨p1820, p1821, p1822, p1823, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn209 : ¬ c3 (node v0 v0) (node (node p1808 p1808) p1809) := by
            intro h
            obtain ⟨p1824, p1825, p1826, p1827, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn210 : ¬ c4 (node v0 v0) (node (node p1808 p1808) p1809) := by
            intro h
            obtain ⟨p1828, p1829, p1830, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn207 hn208 hn209 hn210]
          show v0 = (op (op (op (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
          have hn211 : ¬ c1 (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809)) := by
            intro h
            obtain ⟨p1831, p1832, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn212 : ¬ c2 (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809)) := by
            intro h
            obtain ⟨p1833, p1834, p1835, p1836, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn213 : ¬ c3 (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809)) := by
            intro h
            obtain ⟨p1837, p1838, p1839, p1840, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn214 : ¬ c4 (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809)) := by
            intro h
            obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn211 hn212 hn213 hn214]
          show v0 = (op (op (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
          have hn215 : ¬ c1 (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1844, p1845, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn216 : ¬ c2 (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1846, p1847, p1848, p1849, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn217 : ¬ c3 (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1850, p1851, p1852, p1853, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn218 : ¬ c4 (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1854, p1855, p1856, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn215 hn216 hn217 hn218]
          show v0 = (op (node (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
          have hn219 : ¬ c1 (node (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1857, p1858, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn220 : ¬ c2 (node (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1859, p1860, p1861, p1862, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn221 : ¬ c3 (node (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
            intro h
            obtain ⟨p1863, p1864, p1865, p1866, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy222 : c4 (node (node (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node (node p1808 p1808) p1809))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := c4_intro (node p1795 (node (node (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809)))) (node p1808 (node p1808 (node (node (node (node p1808 p1808) p1809) (node (node p1808 p1808) p1809)) (node (node p1808 p1808) p1809))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) v0 (node (node p1808 p1808) p1809)
          rw [op_c4 hn219 hn220 hn221 hy222]
          show v0 = v0
          rfl
        · by_cases hm223 : c2 p1796 v3
          · obtain ⟨p1870, p1871, p1872, p1873, ea223, eb223⟩ := c2_elim hm223
            have e223_0 : (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)) = v3 := by grind
            subst e223_0
            have e223_1 : (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) = p1796 := by grind
            subst e223_1
            rw [op_c2 hm206 hm223]
            show v0 = (op (op (op (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
            have hn224 : ¬ c1 (node v0 v0) p1871 := by
              intro h
              obtain ⟨p1886, p1887, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c2 (node v0 v0) p1871 := by
              intro h
              obtain ⟨p1888, p1889, p1890, p1891, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c3 (node v0 v0) p1871 := by
              intro h
              obtain ⟨p1892, p1893, p1894, p1895, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn227 : ¬ c4 (node v0 v0) p1871 := by
              intro h
              obtain ⟨p1896, p1897, p1898, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn224 hn225 hn226 hn227]
            show v0 = (op (op (op (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
            have hn228 : ¬ c1 (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871) := by
              intro h
              obtain ⟨p1899, p1900, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c2 (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871) := by
              intro h
              obtain ⟨p1901, p1902, p1903, p1904, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn230 : ¬ c3 (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871) := by
              intro h
              obtain ⟨p1905, p1906, p1907, p1908, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn231 : ¬ c4 (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871) := by
              intro h
              obtain ⟨p1909, p1910, p1911, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn228 hn229 hn230 hn231]
            show v0 = (op (op (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
            have hn232 : ¬ c1 (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1912, p1913, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn233 : ¬ c2 (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1914, p1915, p1916, p1917, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn234 : ¬ c3 (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1918, p1919, p1920, p1921, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn235 : ¬ c4 (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1922, p1923, p1924, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn232 hn233 hn234 hn235]
            show v0 = (op (node (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
            have hn236 : ¬ c1 (node (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1925, p1926, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn237 : ¬ c2 (node (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1927, p1928, p1929, p1930, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn238 : ¬ c3 (node (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
              intro h
              obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy239 : c4 (node (node (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1871)) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := c4_intro (node p1795 (node (node (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872))) (node p1870 (node (node (node (node p1871 p1871) p1872) (node (node p1870 p1870) p1873)) (node (node p1871 p1871) p1872)))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) v0 p1871
            rw [op_c4 hn236 hn237 hn238 hy239]
            show v0 = v0
            rfl
          · by_cases hm240 : c3 p1796 v3
            · obtain ⟨p1938, p1939, p1940, p1941, ea240, eb240⟩ := c3_elim hm240
              have e240_0 : (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))) = v3 := by grind
              subst e240_0
              have e240_1 : (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) = p1796 := by grind
              subst e240_1
              rw [op_c3 hm206 hm223 hm240]
              show v0 = (op (op (op (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
              have hn241 : ¬ c1 (node v0 v0) p1940 := by
                intro h
                obtain ⟨p1958, p1959, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn242 : ¬ c2 (node v0 v0) p1940 := by
                intro h
                obtain ⟨p1960, p1961, p1962, p1963, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn243 : ¬ c3 (node v0 v0) p1940 := by
                intro h
                obtain ⟨p1964, p1965, p1966, p1967, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn244 : ¬ c4 (node v0 v0) p1940 := by
                intro h
                obtain ⟨p1968, p1969, p1970, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn241 hn242 hn243 hn244]
              show v0 = (op (op (op (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
              have hn245 : ¬ c1 (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940) := by
                intro h
                obtain ⟨p1971, p1972, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn246 : ¬ c2 (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940) := by
                intro h
                obtain ⟨p1973, p1974, p1975, p1976, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn247 : ¬ c3 (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940) := by
                intro h
                obtain ⟨p1977, p1978, p1979, p1980, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn248 : ¬ c4 (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940) := by
                intro h
                obtain ⟨p1981, p1982, p1983, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn245 hn246 hn247 hn248]
              show v0 = (op (op (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
              have hn249 : ¬ c1 (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1984, p1985, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn250 : ¬ c2 (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1986, p1987, p1988, p1989, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn251 : ¬ c3 (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1990, p1991, p1992, p1993, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn252 : ¬ c4 (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1994, p1995, p1996, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn249 hn250 hn251 hn252]
              show v0 = (op (node (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
              have hn253 : ¬ c1 (node (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1997, p1998, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn254 : ¬ c2 (node (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p1999, p2000, p2001, p2002, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn255 : ¬ c3 (node (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                intro h
                obtain ⟨p2003, p2004, p2005, p2006, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy256 : c4 (node (node (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p1940)) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := c4_intro (node p1795 (node (node (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941))))) (node p1938 (node p1939 (node (node p1940 p1940) (node (node p1938 p1938) (node (node p1939 p1939) p1941)))))) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) v0 p1940
              rw [op_c4 hn253 hn254 hn255 hy256]
              show v0 = v0
              rfl
            · by_cases hm257 : c4 p1796 v3
              · obtain ⟨p2010, p2011, p2012, ea257, eb257⟩ := c4_elim hm257
                have e257_0 : (node (node v3 (node (node p2011 p2011) p2012)) v3) = p1796 := by grind
                subst e257_0
                have e257_1 : v3 = p2010 := by grind
                subst e257_1
                rw [op_c4 hm206 hm223 hm240 hm257]
                show v0 = (op (op (op (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn258 : ¬ c1 (node v0 v0) p2011 := by
                  intro h
                  obtain ⟨p2032, p2033, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn259 : ¬ c2 (node v0 v0) p2011 := by
                  intro h
                  obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn260 : ¬ c3 (node v0 v0) p2011 := by
                  intro h
                  obtain ⟨p2038, p2039, p2040, p2041, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn261 : ¬ c4 (node v0 v0) p2011 := by
                  intro h
                  obtain ⟨p2042, p2043, p2044, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn258 hn259 hn260 hn261]
                show v0 = (op (op (op (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn262 : ¬ c1 (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011) := by
                  intro h
                  obtain ⟨p2045, p2046, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn263 : ¬ c2 (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011) := by
                  intro h
                  obtain ⟨p2047, p2048, p2049, p2050, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn264 : ¬ c3 (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011) := by
                  intro h
                  obtain ⟨p2051, p2052, p2053, p2054, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn265 : ¬ c4 (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011) := by
                  intro h
                  obtain ⟨p2055, p2056, p2057, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn262 hn263 hn264 hn265]
                show v0 = (op (op (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn266 : ¬ c1 (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2058, p2059, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn267 : ¬ c2 (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2060, p2061, p2062, p2063, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn268 : ¬ c3 (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2064, p2065, p2066, p2067, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn269 : ¬ c4 (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2068, p2069, p2070, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn266 hn267 hn268 hn269]
                show v0 = (op (node (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn270 : ¬ c1 (node (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2071, p2072, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn271 : ¬ c2 (node (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2073, p2074, p2075, p2076, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn272 : ¬ c3 (node (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                  intro h
                  obtain ⟨p2077, p2078, p2079, p2080, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy273 : c4 (node (node (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) p2011)) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := c4_intro (node p1795 (node (node (node (node v3 (node (node p2011 p2011) p2012)) v3) (node (node v3 (node (node p2011 p2011) p2012)) v3)) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) v0 p2011
                rw [op_c4 hn270 hn271 hn272 hy273]
                show v0 = v0
                rfl
              · rw [op_free hm206 hm223 hm240 hm257]
                show v0 = (op (op (op (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (op (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn274 : ¬ c1 (node v0 v0) (node p1796 v3) := by
                  intro h
                  obtain ⟨p2084, p2085, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn275 : ¬ c2 (node v0 v0) (node p1796 v3) := by
                  intro h
                  obtain ⟨p2086, p2087, p2088, p2089, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn276 : ¬ c3 (node v0 v0) (node p1796 v3) := by
                  intro h
                  obtain ⟨p2090, p2091, p2092, p2093, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn277 : ¬ c4 (node v0 v0) (node p1796 v3) := by
                  intro h
                  obtain ⟨p2094, p2095, p2096, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn274 hn275 hn276 hn277]
                show v0 = (op (op (op (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                have hn278 : ¬ c1 (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3)) := by
                  intro h
                  obtain ⟨p2097, p2098, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn279 : ¬ c2 (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3)) := by
                  intro h
                  obtain ⟨p2099, p2100, p2101, p2102, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm280 : c3 (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))
                · obtain ⟨p2103, p2104, p2105, p2106, ea280, eb280⟩ := c3_elim hm280
                  have e280_0 : (node p1794 p1794) = v0 := by grind
                  subst e280_0
                  have e280_1 : (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)) = v3 := by grind
                  subst e280_1
                  have e280_2 : (node p1794 p1794) = p1796 := by grind
                  subst e280_2
                  have e280_3 : (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106) = p1797 := by grind
                  subst e280_3
                  have e280_4 : p1795 = p2103 := by grind
                  subst e280_4
                  have e280_5 : (node (node p1794 p1794) (node p1794 p1794)) = p2104 := by grind
                  subst e280_5
                  have e280_6 : p1794 = p2105 := by grind
                  subst e280_6
                  rw [op_c3 hn278 hn279 hm280]
                  show (node p1794 p1794) = (op (op p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)))))) (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))))
                  have hn281 : ¬ c1 p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2130, p2131, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn282 : ¬ c2 p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2132, p2133, p2134, p2135, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn283 : ¬ c3 p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2136, p2137, p2138, p2139, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn284 : ¬ c4 p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2140, p2141, p2142, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn281 hn282 hn283 hn284]
                  show (node p1794 p1794) = (op (node p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)))))) (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))))
                  have hn285 : ¬ c1 (node p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)))))) (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2143, p2144, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn286 : ¬ c2 (node p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)))))) (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := by
                    intro h
                    obtain ⟨p2145, p2146, p2147, p2148, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy287 : c3 (node p1794 (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)))))) (node p1795 (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node (node p1795 p1795) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106))))) := c3_intro p1794 p1795 (node p1794 p1794) (node (node (node (node p1794 p1794) (node p1794 p1794)) (node (node p1794 p1794) (node p1794 p1794))) p2106)
                  rw [op_c3 hn285 hn286 hy287]
                  show (node p1794 p1794) = (node p1794 p1794)
                  rfl
                · have hn288 : ¬ c4 (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3)) := by
                    intro h
                    obtain ⟨p2153, p2154, p2155, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn278 hn279 hm280 hn288]
                  show v0 = (op (op (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                  have hn289 : ¬ c1 (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2156, p2157, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn290 : ¬ c2 (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2158, p2159, p2160, p2161, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn291 : ¬ c3 (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2162, p2163, p2164, p2165, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn292 : ¬ c4 (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2166, p2167, p2168, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn289 hn290 hn291 hn292]
                  show v0 = (op (node (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))))
                  have hn293 : ¬ c1 (node (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2169, p2170, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn294 : ¬ c2 (node (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2171, p2172, p2173, p2174, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn295 : ¬ c3 (node (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := by
                    intro h
                    obtain ⟨p2175, p2176, p2177, p2178, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy296 : c4 (node (node (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) (node (node v0 v0) (node p1796 v3))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797))))) (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) := c4_intro (node p1795 (node (node p1796 p1796) (node (node p1794 p1794) (node (node p1795 p1795) p1797)))) v0 (node p1796 v3)
                  rw [op_c4 hn293 hn294 hn295 hy296]
                  show v0 = v0
                  rfl
      · by_cases hm297 : c4 v2 v1
        · obtain ⟨p2182, p2183, p2184, ea297, eb297⟩ := c4_elim hm297
          have e297_0 : (node (node v1 (node (node p2183 p2183) p2184)) v1) = v2 := by grind
          subst e297_0
          have e297_1 : v1 = p2182 := by grind
          subst e297_1
          rw [op_c4 hm5 hm90 hm205 hm297]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p2183 v3))) v1) v1)
          by_cases hm298 : c1 p2183 v3
          · obtain ⟨p2198, p2199, ea298, eb298⟩ := c1_elim hm298
            have e298_0 : (node p2198 (node (node (node (node p2198 p2198) p2199) (node (node p2198 p2198) p2199)) (node (node p2198 p2198) p2199))) = v3 := by grind
            subst e298_0
            have e298_1 : (node p2198 (node p2198 (node (node (node (node p2198 p2198) p2199) (node (node p2198 p2198) p2199)) (node (node p2198 p2198) p2199)))) = p2183 := by grind
            subst e298_1
            rw [op_c1 hm298]
            show v0 = (op (op (op v1 (op (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1)
            have hn299 : ¬ c1 (node v0 v0) (node (node p2198 p2198) p2199) := by
              intro h
              obtain ⟨p2212, p2213, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn300 : ¬ c2 (node v0 v0) (node (node p2198 p2198) p2199) := by
              intro h
              obtain ⟨p2214, p2215, p2216, p2217, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn301 : ¬ c3 (node v0 v0) (node (node p2198 p2198) p2199) := by
              intro h
              obtain ⟨p2218, p2219, p2220, p2221, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn302 : ¬ c4 (node v0 v0) (node (node p2198 p2198) p2199) := by
              intro h
              obtain ⟨p2222, p2223, p2224, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn299 hn300 hn301 hn302]
            show v0 = (op (op (op v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1)
            by_cases hm303 : c1 v1 (node (node v0 v0) (node (node p2198 p2198) p2199))
            · obtain ⟨p2225, p2226, ea303, eb303⟩ := c1_elim hm303
              have e303_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) = v1 := by grind
              subst e303_0
              have e303_1 : (node (node (node v0 v0) (node v0 v0)) p2226) = p2198 := by grind
              subst e303_1
              have e303_2 : (node (node (node v0 v0) (node v0 v0)) p2226) = p2199 := by grind
              subst e303_2
              have e303_3 : (node v0 v0) = p2225 := by grind
              subst e303_3
              rw [op_c1 hm303]
              show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))))
              have hn304 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2239, p2240, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn305 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2241, p2242, p2243, p2244, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn306 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2245, p2246, p2247, p2248, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn307 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2249, p2250, p2251, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn304 hn305 hn306 hn307]
              show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))))
              have hn308 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2252, p2253, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn309 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := by
                intro h
                obtain ⟨p2254, p2255, p2256, p2257, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy310 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2226) (node (node (node v0 v0) (node v0 v0)) p2226)) (node (node (node v0 v0) (node v0 v0)) p2226)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2226) (node v0 v0) v0 p2226
              rw [op_c3 hn308 hn309 hy310]
              show v0 = v0
              rfl
            · by_cases hm311 : c2 v1 (node (node v0 v0) (node (node p2198 p2198) p2199))
              · obtain ⟨p2262, p2263, p2264, p2265, ea311, eb311⟩ := c2_elim hm311
                have e311_0 : (node (node p2262 p2262) p2265) = v0 := by grind
                subst e311_0
                have e311_1 : (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) = v1 := by grind
                subst e311_1
                have e311_2 : p2262 = p2198 := by grind
                subst e311_2
                have e311_3 : p2265 = p2199 := by grind
                subst e311_3
                have e311_4 : p2262 = p2263 := by grind
                subst e311_4
                have e311_5 : p2265 = p2264 := by grind
                subst e311_5
                rw [op_c2 hm303 hm311]
                show (node (node p2262 p2262) p2265) = (op (op p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265)))) (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))))
                have hn312 : ¬ c1 p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) := by
                  intro h
                  obtain ⟨p2282, p2283, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn313 : ¬ c2 p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) := by
                  intro h
                  obtain ⟨p2284, p2285, p2286, p2287, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn314 : ¬ c3 p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) := by
                  intro h
                  obtain ⟨p2288, p2289, p2290, p2291, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn315 : ¬ c4 p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) := by
                  intro h
                  obtain ⟨p2292, p2293, p2294, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn312 hn313 hn314 hn315]
                show (node (node p2262 p2262) p2265) = (op (node p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265)))) (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))))
                have hy316 : c1 (node p2262 (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265)))) (node p2262 (node (node (node (node p2262 p2262) p2265) (node (node p2262 p2262) p2265)) (node (node p2262 p2262) p2265))) := c1_intro p2262 p2265
                rw [op_c1 hy316]
                show (node (node p2262 p2262) p2265) = (node (node p2262 p2262) p2265)
                rfl
              · by_cases hm317 : c3 v1 (node (node v0 v0) (node (node p2198 p2198) p2199))
                · obtain ⟨p2297, p2298, p2299, p2300, ea317, eb317⟩ := c3_elim hm317
                  have e317_0 : (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) = v1 := by grind
                  subst e317_0
                  have e317_1 : (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)) = p2199 := by grind
                  subst e317_1
                  have e317_2 : (node v0 v0) = p2298 := by grind
                  subst e317_2
                  have e317_3 : p2198 = p2299 := by grind
                  subst e317_3
                  rw [op_c3 hm303 hm311 hm317]
                  show v0 = (op (op p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)))))) (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))))
                  have hn318 : ¬ c1 p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2321, p2322, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn319 : ¬ c2 p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2323, p2324, p2325, p2326, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn320 : ¬ c3 p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2327, p2328, p2329, p2330, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn321 : ¬ c4 p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2331, p2332, p2333, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn318 hn319 hn320 hn321]
                  show v0 = (op (node p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)))))) (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))))
                  have hn322 : ¬ c1 (node p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)))))) (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2334, p2335, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn323 : ¬ c2 (node p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)))))) (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := by
                    intro h
                    obtain ⟨p2336, p2337, p2338, p2339, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy324 : c3 (node p2198 (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300)))))) (node p2297 (node (node v0 v0) (node (node p2198 p2198) (node (node p2297 p2297) (node (node (node v0 v0) (node v0 v0)) p2300))))) := c3_intro p2198 p2297 v0 (node (node (node v0 v0) (node v0 v0)) p2300)
                  rw [op_c3 hn322 hn323 hy324]
                  show v0 = v0
                  rfl
                · by_cases hm325 : c4 v1 (node (node v0 v0) (node (node p2198 p2198) p2199))
                  · obtain ⟨p2344, p2345, p2346, ea325, eb325⟩ := c4_elim hm325
                    have e325_0 : (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) = v1 := by grind
                    subst e325_0
                    have e325_1 : (node (node v0 v0) (node (node p2198 p2198) p2199)) = p2344 := by grind
                    subst e325_1
                    rw [op_c4 hm303 hm311 hm317 hm325]
                    show v0 = (op (op p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199)))) (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))))
                    have hn326 : ¬ c1 p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := by
                      intro h
                      obtain ⟨p2370, p2371, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn327 : ¬ c2 p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := by
                      intro h
                      obtain ⟨p2372, p2373, p2374, p2375, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn328 : ¬ c3 p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := by
                      intro h
                      obtain ⟨p2376, p2377, p2378, p2379, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn329 : ¬ c4 p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := by
                      intro h
                      obtain ⟨p2380, p2381, p2382, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn326 hn327 hn328 hn329]
                    show v0 = (op (node p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199)))) (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))))
                    have hn330 : ¬ c1 (node p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199)))) (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := by
                      intro h
                      obtain ⟨p2383, p2384, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy331 : c2 (node p2345 (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199)))) (node (node (node (node v0 v0) (node (node p2198 p2198) p2199)) (node (node p2345 p2345) p2346)) (node (node v0 v0) (node (node p2198 p2198) p2199))) := c2_intro p2345 v0 (node (node p2198 p2198) p2199) p2346
                    rw [op_c2 hn330 hy331]
                    show v0 = v0
                    rfl
                  · rw [op_free hm303 hm311 hm317 hm325]
                    show v0 = (op (op (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1)
                    have hn332 : ¬ c1 (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1 := by
                      intro h
                      obtain ⟨p2389, p2390, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn333 : ¬ c2 (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1 := by
                      intro h
                      obtain ⟨p2391, p2392, p2393, p2394, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn334 : ¬ c3 (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1 := by
                      intro h
                      obtain ⟨p2395, p2396, p2397, p2398, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn335 : ¬ c4 (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1 := by
                      intro h
                      obtain ⟨p2399, p2400, p2401, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn332 hn333 hn334 hn335]
                    show v0 = (op (node (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1)
                    have hn336 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1 := by
                      intro h
                      obtain ⟨p2402, p2403, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn337 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1 := by
                      intro h
                      obtain ⟨p2404, p2405, p2406, p2407, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn338 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1 := by
                      intro h
                      obtain ⟨p2408, p2409, p2410, p2411, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy339 : c4 (node (node v1 (node (node v0 v0) (node (node p2198 p2198) p2199))) v1) v1 := c4_intro v1 v0 (node (node p2198 p2198) p2199)
                    rw [op_c4 hn336 hn337 hn338 hy339]
                    show v0 = v0
                    rfl
          · by_cases hm340 : c2 p2183 v3
            · obtain ⟨p2415, p2416, p2417, p2418, ea340, eb340⟩ := c2_elim hm340
              have e340_0 : (node (node (node (node p2416 p2416) p2417) (node (node p2415 p2415) p2418)) (node (node p2416 p2416) p2417)) = v3 := by grind
              subst e340_0
              have e340_1 : (node p2415 (node (node (node (node p2416 p2416) p2417) (node (node p2415 p2415) p2418)) (node (node p2416 p2416) p2417))) = p2183 := by grind
              subst e340_1
              rw [op_c2 hm298 hm340]
              show v0 = (op (op (op v1 (op (node v0 v0) p2416)) v1) v1)
              have hn341 : ¬ c1 (node v0 v0) p2416 := by
                intro h
                obtain ⟨p2435, p2436, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn342 : ¬ c2 (node v0 v0) p2416 := by
                intro h
                obtain ⟨p2437, p2438, p2439, p2440, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn343 : ¬ c3 (node v0 v0) p2416 := by
                intro h
                obtain ⟨p2441, p2442, p2443, p2444, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn344 : ¬ c4 (node v0 v0) p2416 := by
                intro h
                obtain ⟨p2445, p2446, p2447, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn341 hn342 hn343 hn344]
              show v0 = (op (op (op v1 (node (node v0 v0) p2416)) v1) v1)
              by_cases hm345 : c1 v1 (node (node v0 v0) p2416)
              · obtain ⟨p2448, p2449, ea345, eb345⟩ := c1_elim hm345
                have e345_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) = v1 := by grind
                subst e345_0
                have e345_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)) = p2416 := by grind
                subst e345_1
                have e345_2 : (node v0 v0) = p2448 := by grind
                subst e345_2
                rw [op_c1 hm345]
                show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))))
                have hn346 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2464, p2465, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn347 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2466, p2467, p2468, p2469, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn348 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2470, p2471, p2472, p2473, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn349 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2474, p2475, p2476, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn346 hn347 hn348 hn349]
                show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))))
                have hn350 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2477, p2478, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn351 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := by
                  intro h
                  obtain ⟨p2479, p2480, p2481, p2482, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy352 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2449) (node (node (node v0 v0) (node v0 v0)) p2449)) (node (node (node v0 v0) (node v0 v0)) p2449)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2449) (node v0 v0) v0 p2449
                rw [op_c3 hn350 hn351 hy352]
                show v0 = v0
                rfl
              · by_cases hm353 : c2 v1 (node (node v0 v0) p2416)
                · obtain ⟨p2487, p2488, p2489, p2490, ea353, eb353⟩ := c2_elim hm353
                  have e353_0 : (node (node p2487 p2487) p2490) = v0 := by grind
                  subst e353_0
                  have e353_1 : (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) = v1 := by grind
                  subst e353_1
                  have e353_2 : (node (node p2487 p2487) p2490) = p2416 := by grind
                  subst e353_2
                  have e353_3 : p2487 = p2488 := by grind
                  subst e353_3
                  have e353_4 : p2490 = p2489 := by grind
                  subst e353_4
                  rw [op_c2 hm345 hm353]
                  show (node (node p2487 p2487) p2490) = (op (op p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490)))) (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))))
                  have hn354 : ¬ c1 p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) := by
                    intro h
                    obtain ⟨p2509, p2510, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn355 : ¬ c2 p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) := by
                    intro h
                    obtain ⟨p2511, p2512, p2513, p2514, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn356 : ¬ c3 p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) := by
                    intro h
                    obtain ⟨p2515, p2516, p2517, p2518, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn357 : ¬ c4 p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) := by
                    intro h
                    obtain ⟨p2519, p2520, p2521, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn354 hn355 hn356 hn357]
                  show (node (node p2487 p2487) p2490) = (op (node p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490)))) (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))))
                  have hy358 : c1 (node p2487 (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490)))) (node p2487 (node (node (node (node p2487 p2487) p2490) (node (node p2487 p2487) p2490)) (node (node p2487 p2487) p2490))) := c1_intro p2487 p2490
                  rw [op_c1 hy358]
                  show (node (node p2487 p2487) p2490) = (node (node p2487 p2487) p2490)
                  rfl
                · by_cases hm359 : c3 v1 (node (node v0 v0) p2416)
                  · obtain ⟨p2524, p2525, p2526, p2527, ea359, eb359⟩ := c3_elim hm359
                    have e359_0 : (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) = v1 := by grind
                    subst e359_0
                    have e359_1 : (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))) = p2416 := by grind
                    subst e359_1
                    have e359_2 : (node v0 v0) = p2525 := by grind
                    subst e359_2
                    rw [op_c3 hm345 hm353 hm359]
                    show v0 = (op (op p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527)))))) (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))))
                    have hn360 : ¬ c1 p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2550, p2551, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn361 : ¬ c2 p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2552, p2553, p2554, p2555, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn362 : ¬ c3 p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2556, p2557, p2558, p2559, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn363 : ¬ c4 p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2560, p2561, p2562, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn360 hn361 hn362 hn363]
                    show v0 = (op (node p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527)))))) (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))))
                    have hn364 : ¬ c1 (node p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527)))))) (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2563, p2564, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn365 : ¬ c2 (node p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527)))))) (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := by
                      intro h
                      obtain ⟨p2565, p2566, p2567, p2568, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy366 : c3 (node p2526 (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527)))))) (node p2524 (node (node v0 v0) (node (node p2526 p2526) (node (node p2524 p2524) (node (node (node v0 v0) (node v0 v0)) p2527))))) := c3_intro p2526 p2524 v0 (node (node (node v0 v0) (node v0 v0)) p2527)
                    rw [op_c3 hn364 hn365 hy366]
                    show v0 = v0
                    rfl
                  · by_cases hm367 : c4 v1 (node (node v0 v0) p2416)
                    · obtain ⟨p2573, p2574, p2575, ea367, eb367⟩ := c4_elim hm367
                      have e367_0 : (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) = v1 := by grind
                      subst e367_0
                      have e367_1 : (node (node v0 v0) p2416) = p2573 := by grind
                      subst e367_1
                      rw [op_c4 hm345 hm353 hm359 hm367]
                      show v0 = (op (op p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416))) (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)))
                      have hn368 : ¬ c1 p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := by
                        intro h
                        obtain ⟨p2601, p2602, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn369 : ¬ c2 p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := by
                        intro h
                        obtain ⟨p2603, p2604, p2605, p2606, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn370 : ¬ c3 p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := by
                        intro h
                        obtain ⟨p2607, p2608, p2609, p2610, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn371 : ¬ c4 p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := by
                        intro h
                        obtain ⟨p2611, p2612, p2613, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn368 hn369 hn370 hn371]
                      show v0 = (op (node p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416))) (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)))
                      have hn372 : ¬ c1 (node p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416))) (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := by
                        intro h
                        obtain ⟨p2614, p2615, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy373 : c2 (node p2574 (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416))) (node (node (node (node v0 v0) p2416) (node (node p2574 p2574) p2575)) (node (node v0 v0) p2416)) := c2_intro p2574 v0 p2416 p2575
                      rw [op_c2 hn372 hy373]
                      show v0 = v0
                      rfl
                    · rw [op_free hm345 hm353 hm359 hm367]
                      show v0 = (op (op (node v1 (node (node v0 v0) p2416)) v1) v1)
                      have hn374 : ¬ c1 (node v1 (node (node v0 v0) p2416)) v1 := by
                        intro h
                        obtain ⟨p2620, p2621, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn375 : ¬ c2 (node v1 (node (node v0 v0) p2416)) v1 := by
                        intro h
                        obtain ⟨p2622, p2623, p2624, p2625, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn376 : ¬ c3 (node v1 (node (node v0 v0) p2416)) v1 := by
                        intro h
                        obtain ⟨p2626, p2627, p2628, p2629, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn377 : ¬ c4 (node v1 (node (node v0 v0) p2416)) v1 := by
                        intro h
                        obtain ⟨p2630, p2631, p2632, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn374 hn375 hn376 hn377]
                      show v0 = (op (node (node v1 (node (node v0 v0) p2416)) v1) v1)
                      have hn378 : ¬ c1 (node (node v1 (node (node v0 v0) p2416)) v1) v1 := by
                        intro h
                        obtain ⟨p2633, p2634, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn379 : ¬ c2 (node (node v1 (node (node v0 v0) p2416)) v1) v1 := by
                        intro h
                        obtain ⟨p2635, p2636, p2637, p2638, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn380 : ¬ c3 (node (node v1 (node (node v0 v0) p2416)) v1) v1 := by
                        intro h
                        obtain ⟨p2639, p2640, p2641, p2642, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy381 : c4 (node (node v1 (node (node v0 v0) p2416)) v1) v1 := c4_intro v1 v0 p2416
                      rw [op_c4 hn378 hn379 hn380 hy381]
                      show v0 = v0
                      rfl
            · by_cases hm382 : c3 p2183 v3
              · obtain ⟨p2646, p2647, p2648, p2649, ea382, eb382⟩ := c3_elim hm382
                have e382_0 : (node p2647 (node (node p2648 p2648) (node (node p2646 p2646) (node (node p2647 p2647) p2649)))) = v3 := by grind
                subst e382_0
                have e382_1 : (node p2646 (node p2647 (node (node p2648 p2648) (node (node p2646 p2646) (node (node p2647 p2647) p2649))))) = p2183 := by grind
                subst e382_1
                rw [op_c3 hm298 hm340 hm382]
                show v0 = (op (op (op v1 (op (node v0 v0) p2648)) v1) v1)
                have hn383 : ¬ c1 (node v0 v0) p2648 := by
                  intro h
                  obtain ⟨p2670, p2671, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn384 : ¬ c2 (node v0 v0) p2648 := by
                  intro h
                  obtain ⟨p2672, p2673, p2674, p2675, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn385 : ¬ c3 (node v0 v0) p2648 := by
                  intro h
                  obtain ⟨p2676, p2677, p2678, p2679, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn386 : ¬ c4 (node v0 v0) p2648 := by
                  intro h
                  obtain ⟨p2680, p2681, p2682, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn383 hn384 hn385 hn386]
                show v0 = (op (op (op v1 (node (node v0 v0) p2648)) v1) v1)
                by_cases hm387 : c1 v1 (node (node v0 v0) p2648)
                · obtain ⟨p2683, p2684, ea387, eb387⟩ := c1_elim hm387
                  have e387_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) = v1 := by grind
                  subst e387_0
                  have e387_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)) = p2648 := by grind
                  subst e387_1
                  have e387_2 : (node v0 v0) = p2683 := by grind
                  subst e387_2
                  rw [op_c1 hm387]
                  show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))))
                  have hn388 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2703, p2704, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn389 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2705, p2706, p2707, p2708, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn390 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2709, p2710, p2711, p2712, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn391 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2713, p2714, p2715, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn388 hn389 hn390 hn391]
                  show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))))
                  have hn392 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2716, p2717, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn393 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := by
                    intro h
                    obtain ⟨p2718, p2719, p2720, p2721, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy394 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2684) (node (node (node v0 v0) (node v0 v0)) p2684)) (node (node (node v0 v0) (node v0 v0)) p2684)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2684) (node v0 v0) v0 p2684
                  rw [op_c3 hn392 hn393 hy394]
                  show v0 = v0
                  rfl
                · by_cases hm395 : c2 v1 (node (node v0 v0) p2648)
                  · obtain ⟨p2726, p2727, p2728, p2729, ea395, eb395⟩ := c2_elim hm395
                    have e395_0 : (node (node p2726 p2726) p2729) = v0 := by grind
                    subst e395_0
                    have e395_1 : (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) = v1 := by grind
                    subst e395_1
                    have e395_2 : (node (node p2726 p2726) p2729) = p2648 := by grind
                    subst e395_2
                    have e395_3 : p2726 = p2727 := by grind
                    subst e395_3
                    have e395_4 : p2729 = p2728 := by grind
                    subst e395_4
                    rw [op_c2 hm387 hm395]
                    show (node (node p2726 p2726) p2729) = (op (op p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729)))) (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))))
                    have hn396 : ¬ c1 p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) := by
                      intro h
                      obtain ⟨p2752, p2753, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn397 : ¬ c2 p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) := by
                      intro h
                      obtain ⟨p2754, p2755, p2756, p2757, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn398 : ¬ c3 p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) := by
                      intro h
                      obtain ⟨p2758, p2759, p2760, p2761, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn399 : ¬ c4 p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) := by
                      intro h
                      obtain ⟨p2762, p2763, p2764, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn396 hn397 hn398 hn399]
                    show (node (node p2726 p2726) p2729) = (op (node p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729)))) (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))))
                    have hy400 : c1 (node p2726 (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729)))) (node p2726 (node (node (node (node p2726 p2726) p2729) (node (node p2726 p2726) p2729)) (node (node p2726 p2726) p2729))) := c1_intro p2726 p2729
                    rw [op_c1 hy400]
                    show (node (node p2726 p2726) p2729) = (node (node p2726 p2726) p2729)
                    rfl
                  · by_cases hm401 : c3 v1 (node (node v0 v0) p2648)
                    · obtain ⟨p2767, p2768, p2769, p2770, ea401, eb401⟩ := c3_elim hm401
                      have e401_0 : (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) = v1 := by grind
                      subst e401_0
                      have e401_1 : (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))) = p2648 := by grind
                      subst e401_1
                      have e401_2 : (node v0 v0) = p2768 := by grind
                      subst e401_2
                      rw [op_c3 hm387 hm395 hm401]
                      show v0 = (op (op p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770)))))) (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))))
                      have hn402 : ¬ c1 p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2797, p2798, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn403 : ¬ c2 p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2799, p2800, p2801, p2802, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn404 : ¬ c3 p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2803, p2804, p2805, p2806, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn405 : ¬ c4 p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2807, p2808, p2809, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn402 hn403 hn404 hn405]
                      show v0 = (op (node p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770)))))) (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))))
                      have hn406 : ¬ c1 (node p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770)))))) (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2810, p2811, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn407 : ¬ c2 (node p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770)))))) (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := by
                        intro h
                        obtain ⟨p2812, p2813, p2814, p2815, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy408 : c3 (node p2769 (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770)))))) (node p2767 (node (node v0 v0) (node (node p2769 p2769) (node (node p2767 p2767) (node (node (node v0 v0) (node v0 v0)) p2770))))) := c3_intro p2769 p2767 v0 (node (node (node v0 v0) (node v0 v0)) p2770)
                      rw [op_c3 hn406 hn407 hy408]
                      show v0 = v0
                      rfl
                    · by_cases hm409 : c4 v1 (node (node v0 v0) p2648)
                      · obtain ⟨p2820, p2821, p2822, ea409, eb409⟩ := c4_elim hm409
                        have e409_0 : (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) = v1 := by grind
                        subst e409_0
                        have e409_1 : (node (node v0 v0) p2648) = p2820 := by grind
                        subst e409_1
                        rw [op_c4 hm387 hm395 hm401 hm409]
                        show v0 = (op (op p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648))) (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)))
                        have hn410 : ¬ c1 p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := by
                          intro h
                          obtain ⟨p2852, p2853, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn411 : ¬ c2 p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := by
                          intro h
                          obtain ⟨p2854, p2855, p2856, p2857, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn412 : ¬ c3 p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := by
                          intro h
                          obtain ⟨p2858, p2859, p2860, p2861, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn413 : ¬ c4 p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := by
                          intro h
                          obtain ⟨p2862, p2863, p2864, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn410 hn411 hn412 hn413]
                        show v0 = (op (node p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648))) (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)))
                        have hn414 : ¬ c1 (node p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648))) (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := by
                          intro h
                          obtain ⟨p2865, p2866, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy415 : c2 (node p2821 (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648))) (node (node (node (node v0 v0) p2648) (node (node p2821 p2821) p2822)) (node (node v0 v0) p2648)) := c2_intro p2821 v0 p2648 p2822
                        rw [op_c2 hn414 hy415]
                        show v0 = v0
                        rfl
                      · rw [op_free hm387 hm395 hm401 hm409]
                        show v0 = (op (op (node v1 (node (node v0 v0) p2648)) v1) v1)
                        have hn416 : ¬ c1 (node v1 (node (node v0 v0) p2648)) v1 := by
                          intro h
                          obtain ⟨p2871, p2872, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn417 : ¬ c2 (node v1 (node (node v0 v0) p2648)) v1 := by
                          intro h
                          obtain ⟨p2873, p2874, p2875, p2876, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn418 : ¬ c3 (node v1 (node (node v0 v0) p2648)) v1 := by
                          intro h
                          obtain ⟨p2877, p2878, p2879, p2880, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn419 : ¬ c4 (node v1 (node (node v0 v0) p2648)) v1 := by
                          intro h
                          obtain ⟨p2881, p2882, p2883, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn416 hn417 hn418 hn419]
                        show v0 = (op (node (node v1 (node (node v0 v0) p2648)) v1) v1)
                        have hn420 : ¬ c1 (node (node v1 (node (node v0 v0) p2648)) v1) v1 := by
                          intro h
                          obtain ⟨p2884, p2885, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn421 : ¬ c2 (node (node v1 (node (node v0 v0) p2648)) v1) v1 := by
                          intro h
                          obtain ⟨p2886, p2887, p2888, p2889, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn422 : ¬ c3 (node (node v1 (node (node v0 v0) p2648)) v1) v1 := by
                          intro h
                          obtain ⟨p2890, p2891, p2892, p2893, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy423 : c4 (node (node v1 (node (node v0 v0) p2648)) v1) v1 := c4_intro v1 v0 p2648
                        rw [op_c4 hn420 hn421 hn422 hy423]
                        show v0 = v0
                        rfl
              · by_cases hm424 : c4 p2183 v3
                · obtain ⟨p2897, p2898, p2899, ea424, eb424⟩ := c4_elim hm424
                  have e424_0 : (node (node v3 (node (node p2898 p2898) p2899)) v3) = p2183 := by grind
                  subst e424_0
                  have e424_1 : v3 = p2897 := by grind
                  subst e424_1
                  rw [op_c4 hm298 hm340 hm382 hm424]
                  show v0 = (op (op (op v1 (op (node v0 v0) p2898)) v1) v1)
                  have hn425 : ¬ c1 (node v0 v0) p2898 := by
                    intro h
                    obtain ⟨p2923, p2924, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn426 : ¬ c2 (node v0 v0) p2898 := by
                    intro h
                    obtain ⟨p2925, p2926, p2927, p2928, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn427 : ¬ c3 (node v0 v0) p2898 := by
                    intro h
                    obtain ⟨p2929, p2930, p2931, p2932, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn428 : ¬ c4 (node v0 v0) p2898 := by
                    intro h
                    obtain ⟨p2933, p2934, p2935, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn425 hn426 hn427 hn428]
                  show v0 = (op (op (op v1 (node (node v0 v0) p2898)) v1) v1)
                  by_cases hm429 : c1 v1 (node (node v0 v0) p2898)
                  · obtain ⟨p2936, p2937, ea429, eb429⟩ := c1_elim hm429
                    have e429_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) = v1 := by grind
                    subst e429_0
                    have e429_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)) = p2898 := by grind
                    subst e429_1
                    have e429_2 : (node v0 v0) = p2936 := by grind
                    subst e429_2
                    rw [op_c1 hm429]
                    show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))))
                    have hn430 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2960, p2961, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn431 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2962, p2963, p2964, p2965, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn432 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2966, p2967, p2968, p2969, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn433 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2970, p2971, p2972, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn430 hn431 hn432 hn433]
                    show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))))
                    have hn434 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2973, p2974, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn435 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := by
                      intro h
                      obtain ⟨p2975, p2976, p2977, p2978, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy436 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2937) (node (node (node v0 v0) (node v0 v0)) p2937)) (node (node (node v0 v0) (node v0 v0)) p2937)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2937) (node v0 v0) v0 p2937
                    rw [op_c3 hn434 hn435 hy436]
                    show v0 = v0
                    rfl
                  · by_cases hm437 : c2 v1 (node (node v0 v0) p2898)
                    · obtain ⟨p2983, p2984, p2985, p2986, ea437, eb437⟩ := c2_elim hm437
                      have e437_0 : (node (node p2983 p2983) p2986) = v0 := by grind
                      subst e437_0
                      have e437_1 : (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) = v1 := by grind
                      subst e437_1
                      have e437_2 : (node (node p2983 p2983) p2986) = p2898 := by grind
                      subst e437_2
                      have e437_3 : p2983 = p2984 := by grind
                      subst e437_3
                      have e437_4 : p2986 = p2985 := by grind
                      subst e437_4
                      rw [op_c2 hm429 hm437]
                      show (node (node p2983 p2983) p2986) = (op (op p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986)))) (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))))
                      have hn438 : ¬ c1 p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) := by
                        intro h
                        obtain ⟨p3013, p3014, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn439 : ¬ c2 p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) := by
                        intro h
                        obtain ⟨p3015, p3016, p3017, p3018, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn440 : ¬ c3 p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) := by
                        intro h
                        obtain ⟨p3019, p3020, p3021, p3022, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn441 : ¬ c4 p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) := by
                        intro h
                        obtain ⟨p3023, p3024, p3025, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn438 hn439 hn440 hn441]
                      show (node (node p2983 p2983) p2986) = (op (node p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986)))) (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))))
                      have hy442 : c1 (node p2983 (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986)))) (node p2983 (node (node (node (node p2983 p2983) p2986) (node (node p2983 p2983) p2986)) (node (node p2983 p2983) p2986))) := c1_intro p2983 p2986
                      rw [op_c1 hy442]
                      show (node (node p2983 p2983) p2986) = (node (node p2983 p2983) p2986)
                      rfl
                    · by_cases hm443 : c3 v1 (node (node v0 v0) p2898)
                      · obtain ⟨p3028, p3029, p3030, p3031, ea443, eb443⟩ := c3_elim hm443
                        have e443_0 : (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) = v1 := by grind
                        subst e443_0
                        have e443_1 : (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))) = p2898 := by grind
                        subst e443_1
                        have e443_2 : (node v0 v0) = p3029 := by grind
                        subst e443_2
                        rw [op_c3 hm429 hm437 hm443]
                        show v0 = (op (op p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031)))))) (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))))
                        have hn444 : ¬ c1 p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3062, p3063, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn445 : ¬ c2 p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3064, p3065, p3066, p3067, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn446 : ¬ c3 p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3068, p3069, p3070, p3071, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn447 : ¬ c4 p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3072, p3073, p3074, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn444 hn445 hn446 hn447]
                        show v0 = (op (node p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031)))))) (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))))
                        have hn448 : ¬ c1 (node p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031)))))) (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3075, p3076, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn449 : ¬ c2 (node p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031)))))) (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := by
                          intro h
                          obtain ⟨p3077, p3078, p3079, p3080, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy450 : c3 (node p3030 (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031)))))) (node p3028 (node (node v0 v0) (node (node p3030 p3030) (node (node p3028 p3028) (node (node (node v0 v0) (node v0 v0)) p3031))))) := c3_intro p3030 p3028 v0 (node (node (node v0 v0) (node v0 v0)) p3031)
                        rw [op_c3 hn448 hn449 hy450]
                        show v0 = v0
                        rfl
                      · by_cases hm451 : c4 v1 (node (node v0 v0) p2898)
                        · obtain ⟨p3085, p3086, p3087, ea451, eb451⟩ := c4_elim hm451
                          have e451_0 : (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) = v1 := by grind
                          subst e451_0
                          have e451_1 : (node (node v0 v0) p2898) = p3085 := by grind
                          subst e451_1
                          rw [op_c4 hm429 hm437 hm443 hm451]
                          show v0 = (op (op p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898))) (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)))
                          have hn452 : ¬ c1 p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := by
                            intro h
                            obtain ⟨p3121, p3122, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn453 : ¬ c2 p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := by
                            intro h
                            obtain ⟨p3123, p3124, p3125, p3126, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn454 : ¬ c3 p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := by
                            intro h
                            obtain ⟨p3127, p3128, p3129, p3130, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn455 : ¬ c4 p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := by
                            intro h
                            obtain ⟨p3131, p3132, p3133, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn452 hn453 hn454 hn455]
                          show v0 = (op (node p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898))) (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)))
                          have hn456 : ¬ c1 (node p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898))) (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := by
                            intro h
                            obtain ⟨p3134, p3135, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy457 : c2 (node p3086 (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898))) (node (node (node (node v0 v0) p2898) (node (node p3086 p3086) p3087)) (node (node v0 v0) p2898)) := c2_intro p3086 v0 p2898 p3087
                          rw [op_c2 hn456 hy457]
                          show v0 = v0
                          rfl
                        · rw [op_free hm429 hm437 hm443 hm451]
                          show v0 = (op (op (node v1 (node (node v0 v0) p2898)) v1) v1)
                          have hn458 : ¬ c1 (node v1 (node (node v0 v0) p2898)) v1 := by
                            intro h
                            obtain ⟨p3140, p3141, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn459 : ¬ c2 (node v1 (node (node v0 v0) p2898)) v1 := by
                            intro h
                            obtain ⟨p3142, p3143, p3144, p3145, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn460 : ¬ c3 (node v1 (node (node v0 v0) p2898)) v1 := by
                            intro h
                            obtain ⟨p3146, p3147, p3148, p3149, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn461 : ¬ c4 (node v1 (node (node v0 v0) p2898)) v1 := by
                            intro h
                            obtain ⟨p3150, p3151, p3152, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn458 hn459 hn460 hn461]
                          show v0 = (op (node (node v1 (node (node v0 v0) p2898)) v1) v1)
                          have hn462 : ¬ c1 (node (node v1 (node (node v0 v0) p2898)) v1) v1 := by
                            intro h
                            obtain ⟨p3153, p3154, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn463 : ¬ c2 (node (node v1 (node (node v0 v0) p2898)) v1) v1 := by
                            intro h
                            obtain ⟨p3155, p3156, p3157, p3158, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn464 : ¬ c3 (node (node v1 (node (node v0 v0) p2898)) v1) v1 := by
                            intro h
                            obtain ⟨p3159, p3160, p3161, p3162, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy465 : c4 (node (node v1 (node (node v0 v0) p2898)) v1) v1 := c4_intro v1 v0 p2898
                          rw [op_c4 hn462 hn463 hn464 hy465]
                          show v0 = v0
                          rfl
                · rw [op_free hm298 hm340 hm382 hm424]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node p2183 v3))) v1) v1)
                  have hn466 : ¬ c1 (node v0 v0) (node p2183 v3) := by
                    intro h
                    obtain ⟨p3166, p3167, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn467 : ¬ c2 (node v0 v0) (node p2183 v3) := by
                    intro h
                    obtain ⟨p3168, p3169, p3170, p3171, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn468 : ¬ c3 (node v0 v0) (node p2183 v3) := by
                    intro h
                    obtain ⟨p3172, p3173, p3174, p3175, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn469 : ¬ c4 (node v0 v0) (node p2183 v3) := by
                    intro h
                    obtain ⟨p3176, p3177, p3178, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn466 hn467 hn468 hn469]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node p2183 v3))) v1) v1)
                  by_cases hm470 : c1 v1 (node (node v0 v0) (node p2183 v3))
                  · obtain ⟨p3179, p3180, ea470, eb470⟩ := c1_elim hm470
                    have e470_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) = v1 := by grind
                    subst e470_0
                    have e470_1 : (node (node (node v0 v0) (node v0 v0)) p3180) = v3 := by grind
                    subst e470_1
                    have e470_2 : (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) = p2183 := by grind
                    subst e470_2
                    have e470_3 : (node v0 v0) = p3179 := by grind
                    subst e470_3
                    rw [op_c1 hm470]
                    show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))))
                    have hn471 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3206, p3207, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn472 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3208, p3209, p3210, p3211, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn473 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3212, p3213, p3214, p3215, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn474 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3216, p3217, p3218, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn471 hn472 hn473 hn474]
                    show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))))
                    have hn475 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3219, p3220, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn476 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := by
                      intro h
                      obtain ⟨p3221, p3222, p3223, p3224, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy477 : c3 (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3180) (node (node (node v0 v0) (node v0 v0)) p3180)) (node (node (node v0 v0) (node v0 v0)) p3180)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p3180) (node v0 v0) v0 p3180
                    rw [op_c3 hn475 hn476 hy477]
                    show v0 = v0
                    rfl
                  · by_cases hm478 : c2 v1 (node (node v0 v0) (node p2183 v3))
                    · obtain ⟨p3229, p3230, p3231, p3232, ea478, eb478⟩ := c2_elim hm478
                      have e478_0 : (node (node p3229 p3229) p3232) = v0 := by grind
                      subst e478_0
                      have e478_1 : (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) = v1 := by grind
                      subst e478_1
                      have e478_2 : p3232 = v3 := by grind
                      subst e478_2
                      have e478_3 : (node p3229 p3229) = p2183 := by grind
                      subst e478_3
                      have e478_4 : p3229 = p3230 := by grind
                      subst e478_4
                      have e478_5 : p3232 = p3231 := by grind
                      subst e478_5
                      rw [op_c2 hm470 hm478]
                      show (node (node p3229 p3229) p3232) = (op (op p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232)))) (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))))
                      have hn479 : ¬ c1 p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) := by
                        intro h
                        obtain ⟨p3262, p3263, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn480 : ¬ c2 p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) := by
                        intro h
                        obtain ⟨p3264, p3265, p3266, p3267, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn481 : ¬ c3 p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) := by
                        intro h
                        obtain ⟨p3268, p3269, p3270, p3271, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn482 : ¬ c4 p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) := by
                        intro h
                        obtain ⟨p3272, p3273, p3274, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn479 hn480 hn481 hn482]
                      show (node (node p3229 p3229) p3232) = (op (node p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232)))) (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))))
                      have hy483 : c1 (node p3229 (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232)))) (node p3229 (node (node (node (node p3229 p3229) p3232) (node (node p3229 p3229) p3232)) (node (node p3229 p3229) p3232))) := c1_intro p3229 p3232
                      rw [op_c1 hy483]
                      show (node (node p3229 p3229) p3232) = (node (node p3229 p3229) p3232)
                      rfl
                    · by_cases hm484 : c3 v1 (node (node v0 v0) (node p2183 v3))
                      · obtain ⟨p3277, p3278, p3279, p3280, ea484, eb484⟩ := c3_elim hm484
                        have e484_0 : (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) = v1 := by grind
                        subst e484_0
                        have e484_1 : (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)) = v3 := by grind
                        subst e484_1
                        have e484_2 : (node p3279 p3279) = p2183 := by grind
                        subst e484_2
                        have e484_3 : (node v0 v0) = p3278 := by grind
                        subst e484_3
                        rw [op_c3 hm470 hm478 hm484]
                        show v0 = (op (op p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)))))) (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))))
                        have hn485 : ¬ c1 p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3314, p3315, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn486 : ¬ c2 p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3316, p3317, p3318, p3319, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn487 : ¬ c3 p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3320, p3321, p3322, p3323, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn488 : ¬ c4 p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3324, p3325, p3326, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn485 hn486 hn487 hn488]
                        show v0 = (op (node p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)))))) (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))))
                        have hn489 : ¬ c1 (node p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)))))) (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3327, p3328, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn490 : ¬ c2 (node p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)))))) (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := by
                          intro h
                          obtain ⟨p3329, p3330, p3331, p3332, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy491 : c3 (node p3279 (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280)))))) (node p3277 (node (node v0 v0) (node (node p3279 p3279) (node (node p3277 p3277) (node (node (node v0 v0) (node v0 v0)) p3280))))) := c3_intro p3279 p3277 v0 (node (node (node v0 v0) (node v0 v0)) p3280)
                        rw [op_c3 hn489 hn490 hy491]
                        show v0 = v0
                        rfl
                      · by_cases hm492 : c4 v1 (node (node v0 v0) (node p2183 v3))
                        · obtain ⟨p3337, p3338, p3339, ea492, eb492⟩ := c4_elim hm492
                          have e492_0 : (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) = v1 := by grind
                          subst e492_0
                          have e492_1 : (node (node v0 v0) (node p2183 v3)) = p3337 := by grind
                          subst e492_1
                          rw [op_c4 hm470 hm478 hm484 hm492]
                          show v0 = (op (op p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3)))) (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))))
                          have hn493 : ¬ c1 p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := by
                            intro h
                            obtain ⟨p3376, p3377, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn494 : ¬ c2 p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := by
                            intro h
                            obtain ⟨p3378, p3379, p3380, p3381, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn495 : ¬ c3 p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := by
                            intro h
                            obtain ⟨p3382, p3383, p3384, p3385, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn496 : ¬ c4 p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := by
                            intro h
                            obtain ⟨p3386, p3387, p3388, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn493 hn494 hn495 hn496]
                          show v0 = (op (node p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3)))) (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))))
                          have hn497 : ¬ c1 (node p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3)))) (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := by
                            intro h
                            obtain ⟨p3389, p3390, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy498 : c2 (node p3338 (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3)))) (node (node (node (node v0 v0) (node p2183 v3)) (node (node p3338 p3338) p3339)) (node (node v0 v0) (node p2183 v3))) := c2_intro p3338 v0 (node p2183 v3) p3339
                          rw [op_c2 hn497 hy498]
                          show v0 = v0
                          rfl
                        · rw [op_free hm470 hm478 hm484 hm492]
                          show v0 = (op (op (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1)
                          have hn499 : ¬ c1 (node v1 (node (node v0 v0) (node p2183 v3))) v1 := by
                            intro h
                            obtain ⟨p3395, p3396, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn500 : ¬ c2 (node v1 (node (node v0 v0) (node p2183 v3))) v1 := by
                            intro h
                            obtain ⟨p3397, p3398, p3399, p3400, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn501 : ¬ c3 (node v1 (node (node v0 v0) (node p2183 v3))) v1 := by
                            intro h
                            obtain ⟨p3401, p3402, p3403, p3404, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn502 : ¬ c4 (node v1 (node (node v0 v0) (node p2183 v3))) v1 := by
                            intro h
                            obtain ⟨p3405, p3406, p3407, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn499 hn500 hn501 hn502]
                          show v0 = (op (node (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1)
                          have hn503 : ¬ c1 (node (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1 := by
                            intro h
                            obtain ⟨p3408, p3409, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn504 : ¬ c2 (node (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1 := by
                            intro h
                            obtain ⟨p3410, p3411, p3412, p3413, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn505 : ¬ c3 (node (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1 := by
                            intro h
                            obtain ⟨p3414, p3415, p3416, p3417, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy506 : c4 (node (node v1 (node (node v0 v0) (node p2183 v3))) v1) v1 := c4_intro v1 v0 (node p2183 v3)
                          rw [op_c4 hn503 hn504 hn505 hy506]
                          show v0 = v0
                          rfl
        · rw [op_free hm5 hm90 hm205 hm297]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v1) v3))) v1) v1)
          by_cases hm507 : c1 (node v2 v1) v3
          · obtain ⟨p3421, p3422, ea507, eb507⟩ := c1_elim hm507
            have e507_0 : (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) = v1 := by grind
            subst e507_0
            have e507_1 : (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) = v3 := by grind
            subst e507_1
            have e507_2 : v2 = p3421 := by grind
            subst e507_2
            rw [op_c1 hm507]
            show v0 = (op (op (op (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (op (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))))
            have hn508 : ¬ c1 (node v0 v0) (node (node v2 v2) p3422) := by
              intro h
              obtain ⟨p3438, p3439, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn509 : ¬ c2 (node v0 v0) (node (node v2 v2) p3422) := by
              intro h
              obtain ⟨p3440, p3441, p3442, p3443, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn510 : ¬ c3 (node v0 v0) (node (node v2 v2) p3422) := by
              intro h
              obtain ⟨p3444, p3445, p3446, p3447, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn511 : ¬ c4 (node v0 v0) (node (node v2 v2) p3422) := by
              intro h
              obtain ⟨p3448, p3449, p3450, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn508 hn509 hn510 hn511]
            show v0 = (op (op (op (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))))
            have hn512 : ¬ c1 (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422)) := by
              intro h
              obtain ⟨p3451, p3452, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm513 : c2 (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))
            · obtain ⟨p3453, p3454, p3455, p3456, ea513, eb513⟩ := c2_elim hm513
              have e513_0 : (node (node p3453 p3453) p3456) = v0 := by grind
              subst e513_0
              have e513_1 : p3453 = v2 := by grind
              subst e513_1
              have e513_2 : p3456 = p3422 := by grind
              subst e513_2
              have e513_3 : p3453 = p3454 := by grind
              subst e513_3
              have e513_4 : p3456 = p3455 := by grind
              subst e513_4
              rw [op_c2 hn512 hm513]
              show (node (node p3453 p3453) p3456) = (op (op p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456)))) (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))))
              have hn514 : ¬ c1 p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))) := by
                intro h
                obtain ⟨p3474, p3475, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn515 : ¬ c2 p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))) := by
                intro h
                obtain ⟨p3476, p3477, p3478, p3479, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn516 : ¬ c3 p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))) := by
                intro h
                obtain ⟨p3480, p3481, p3482, p3483, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn517 : ¬ c4 p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))) := by
                intro h
                obtain ⟨p3484, p3485, p3486, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn514 hn515 hn516 hn517]
              show (node (node p3453 p3453) p3456) = (op (node p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456)))) (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))))
              have hy518 : c1 (node p3453 (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456)))) (node p3453 (node (node (node (node p3453 p3453) p3456) (node (node p3453 p3453) p3456)) (node (node p3453 p3453) p3456))) := c1_intro p3453 p3456
              rw [op_c1 hy518]
              show (node (node p3453 p3453) p3456) = (node (node p3453 p3453) p3456)
              rfl
            · have hn519 : ¬ c3 (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422)) := by
                intro h
                obtain ⟨p3489, p3490, p3491, p3492, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn520 : ¬ c4 (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422)) := by
                intro h
                obtain ⟨p3493, p3494, p3495, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn512 hm513 hn519 hn520]
              show v0 = (op (op (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))))
              have hn521 : ¬ c1 (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3496, p3497, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn522 : ¬ c2 (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3498, p3499, p3500, p3501, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn523 : ¬ c3 (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3502, p3503, p3504, p3505, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn524 : ¬ c4 (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3506, p3507, p3508, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn521 hn522 hn523 hn524]
              show v0 = (op (node (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))))
              have hn525 : ¬ c1 (node (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3509, p3510, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn526 : ¬ c2 (node (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3511, p3512, p3513, p3514, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn527 : ¬ c3 (node (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := by
                intro h
                obtain ⟨p3515, p3516, p3517, p3518, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy528 : c4 (node (node (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) (node (node v0 v0) (node (node v2 v2) p3422))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422)))) (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) := c4_intro (node v2 (node (node (node (node v2 v2) p3422) (node (node v2 v2) p3422)) (node (node v2 v2) p3422))) v0 (node (node v2 v2) p3422)
              rw [op_c4 hn525 hn526 hn527 hy528]
              show v0 = v0
              rfl
          · by_cases hm529 : c2 (node v2 v1) v3
            · obtain ⟨p3522, p3523, p3524, p3525, ea529, eb529⟩ := c2_elim hm529
              have e529_0 : (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) = v1 := by grind
              subst e529_0
              have e529_1 : (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) = v3 := by grind
              subst e529_1
              have e529_2 : v2 = p3522 := by grind
              subst e529_2
              rw [op_c2 hm507 hm529]
              show v0 = (op (op (op (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (op (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)))
              have hn530 : ¬ c1 (node v0 v0) p3523 := by
                intro h
                obtain ⟨p3545, p3546, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn531 : ¬ c2 (node v0 v0) p3523 := by
                intro h
                obtain ⟨p3547, p3548, p3549, p3550, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn532 : ¬ c3 (node v0 v0) p3523 := by
                intro h
                obtain ⟨p3551, p3552, p3553, p3554, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn533 : ¬ c4 (node v0 v0) p3523 := by
                intro h
                obtain ⟨p3555, p3556, p3557, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn530 hn531 hn532 hn533]
              show v0 = (op (op (op (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)))
              have hn534 : ¬ c1 (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523) := by
                intro h
                obtain ⟨p3558, p3559, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn535 : ¬ c2 (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523) := by
                intro h
                obtain ⟨p3560, p3561, p3562, p3563, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn536 : ¬ c3 (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523) := by
                intro h
                obtain ⟨p3564, p3565, p3566, p3567, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm537 : c4 (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)
              · obtain ⟨p3568, p3569, p3570, ea537, eb537⟩ := c4_elim hm537
                have e537_0 : p3524 = v0 := by grind
                subst e537_0
                have e537_1 : p3524 = p3523 := by grind
                subst e537_1
                have e537_2 : (node (node p3524 p3524) p3524) = p3568 := by grind
                subst e537_2
                have e537_3 : v2 = p3569 := by grind
                subst e537_3
                have e537_4 : p3525 = p3570 := by grind
                subst e537_4
                rw [op_c4 hn534 hn535 hn536 hm537]
                show p3524 = (op (op v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524))) (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)))
                have hn538 : ¬ c1 v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := by
                  intro h
                  obtain ⟨p3589, p3590, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn539 : ¬ c2 v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := by
                  intro h
                  obtain ⟨p3591, p3592, p3593, p3594, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn540 : ¬ c3 v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := by
                  intro h
                  obtain ⟨p3595, p3596, p3597, p3598, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn541 : ¬ c4 v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := by
                  intro h
                  obtain ⟨p3599, p3600, p3601, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn538 hn539 hn540 hn541]
                show p3524 = (op (node v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524))) (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)))
                have hn542 : ¬ c1 (node v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524))) (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := by
                  intro h
                  obtain ⟨p3602, p3603, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy543 : c2 (node v2 (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524))) (node (node (node (node p3524 p3524) p3524) (node (node v2 v2) p3525)) (node (node p3524 p3524) p3524)) := c2_intro v2 p3524 p3524 p3525
                rw [op_c2 hn542 hy543]
                show p3524 = p3524
                rfl
              · rw [op_free hn534 hn535 hn536 hm537]
                show v0 = (op (op (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)))
                have hn544 : ¬ c1 (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3608, p3609, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn545 : ¬ c2 (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3610, p3611, p3612, p3613, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn546 : ¬ c3 (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3614, p3615, p3616, p3617, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn547 : ¬ c4 (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3618, p3619, p3620, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn544 hn545 hn546 hn547]
                show v0 = (op (node (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)))
                have hn548 : ¬ c1 (node (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3621, p3622, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn549 : ¬ c2 (node (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3623, p3624, p3625, p3626, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn550 : ¬ c3 (node (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := by
                  intro h
                  obtain ⟨p3627, p3628, p3629, p3630, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy551 : c4 (node (node (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) (node (node v0 v0) p3523)) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524))) (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) := c4_intro (node (node (node (node p3523 p3523) p3524) (node (node v2 v2) p3525)) (node (node p3523 p3523) p3524)) v0 p3523
                rw [op_c4 hn548 hn549 hn550 hy551]
                show v0 = v0
                rfl
            · by_cases hm552 : c3 (node v2 v1) v3
              · obtain ⟨p3634, p3635, p3636, p3637, ea552, eb552⟩ := c3_elim hm552
                have e552_0 : (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) = v1 := by grind
                subst e552_0
                have e552_1 : (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) = v3 := by grind
                subst e552_1
                have e552_2 : v2 = p3634 := by grind
                subst e552_2
                rw [op_c3 hm507 hm529 hm552]
                show v0 = (op (op (op (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (op (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))))
                have hn553 : ¬ c1 (node v0 v0) p3636 := by
                  intro h
                  obtain ⟨p3661, p3662, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn554 : ¬ c2 (node v0 v0) p3636 := by
                  intro h
                  obtain ⟨p3663, p3664, p3665, p3666, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn555 : ¬ c3 (node v0 v0) p3636 := by
                  intro h
                  obtain ⟨p3667, p3668, p3669, p3670, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn556 : ¬ c4 (node v0 v0) p3636 := by
                  intro h
                  obtain ⟨p3671, p3672, p3673, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn553 hn554 hn555 hn556]
                show v0 = (op (op (op (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))))
                have hn557 : ¬ c1 (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636) := by
                  intro h
                  obtain ⟨p3674, p3675, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn558 : ¬ c2 (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636) := by
                  intro h
                  obtain ⟨p3676, p3677, p3678, p3679, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro p3635 (node (node p3635 p3635) p3637)
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn559 : ¬ c3 (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636) := by
                  intro h
                  obtain ⟨p3695, p3696, p3697, p3698, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn560 : ¬ c4 (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636) := by
                  intro h
                  obtain ⟨p3699, p3700, p3701, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn557 hn558 hn559 hn560]
                show v0 = (op (op (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))))
                have hn561 : ¬ c1 (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3702, p3703, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn562 : ¬ c2 (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3704, p3705, p3706, p3707, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn563 : ¬ c3 (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3708, p3709, p3710, p3711, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn564 : ¬ c4 (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3712, p3713, p3714, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn561 hn562 hn563 hn564]
                show v0 = (op (node (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))))
                have hn565 : ¬ c1 (node (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3715, p3716, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn566 : ¬ c2 (node (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3717, p3718, p3719, p3720, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn567 : ¬ c3 (node (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := by
                  intro h
                  obtain ⟨p3721, p3722, p3723, p3724, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy568 : c4 (node (node (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) (node (node v0 v0) p3636)) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637))))) (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) := c4_intro (node p3635 (node (node p3636 p3636) (node (node v2 v2) (node (node p3635 p3635) p3637)))) v0 p3636
                rw [op_c4 hn565 hn566 hn567 hy568]
                show v0 = v0
                rfl
              · by_cases hm569 : c4 (node v2 v1) v3
                · obtain ⟨p3728, p3729, p3730, ea569, eb569⟩ := c4_elim hm569
                  have e569_0 : (node v1 (node (node p3729 p3729) p3730)) = v2 := by grind
                  subst e569_0
                  have e569_1 : v1 = v3 := by grind
                  subst e569_1
                  have e569_2 : v1 = p3728 := by grind
                  subst e569_2
                  rw [op_c4 hm507 hm529 hm552 hm569]
                  show v0 = (op (op (op v1 (op (node v0 v0) p3729)) v1) v1)
                  have hn570 : ¬ c1 (node v0 v0) p3729 := by
                    intro h
                    obtain ⟨p3757, p3758, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn571 : ¬ c2 (node v0 v0) p3729 := by
                    intro h
                    obtain ⟨p3759, p3760, p3761, p3762, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn572 : ¬ c3 (node v0 v0) p3729 := by
                    intro h
                    obtain ⟨p3763, p3764, p3765, p3766, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn573 : ¬ c4 (node v0 v0) p3729 := by
                    intro h
                    obtain ⟨p3767, p3768, p3769, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn570 hn571 hn572 hn573]
                  show v0 = (op (op (op v1 (node (node v0 v0) p3729)) v1) v1)
                  by_cases hm574 : c1 v1 (node (node v0 v0) p3729)
                  · obtain ⟨p3770, p3771, ea574, eb574⟩ := c1_elim hm574
                    have e574_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) = v1 := by grind
                    subst e574_0
                    have e574_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)) = p3729 := by grind
                    subst e574_1
                    have e574_2 : (node v0 v0) = p3770 := by grind
                    subst e574_2
                    rw [op_c1 hm574]
                    show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))))
                    have hn575 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3797, p3798, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn576 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3799, p3800, p3801, p3802, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn577 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3803, p3804, p3805, p3806, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn578 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3807, p3808, p3809, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn575 hn576 hn577 hn578]
                    show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))))
                    have hn579 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3810, p3811, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn580 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := by
                      intro h
                      obtain ⟨p3812, p3813, p3814, p3815, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy581 : c3 (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p3771) (node (node (node v0 v0) (node v0 v0)) p3771)) (node (node (node v0 v0) (node v0 v0)) p3771)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p3771) (node v0 v0) v0 p3771
                    rw [op_c3 hn579 hn580 hy581]
                    show v0 = v0
                    rfl
                  · by_cases hm582 : c2 v1 (node (node v0 v0) p3729)
                    · obtain ⟨p3820, p3821, p3822, p3823, ea582, eb582⟩ := c2_elim hm582
                      have e582_0 : (node (node p3820 p3820) p3823) = v0 := by grind
                      subst e582_0
                      have e582_1 : (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) = v1 := by grind
                      subst e582_1
                      have e582_2 : (node (node p3820 p3820) p3823) = p3729 := by grind
                      subst e582_2
                      have e582_3 : p3820 = p3821 := by grind
                      subst e582_3
                      have e582_4 : p3823 = p3822 := by grind
                      subst e582_4
                      rw [op_c2 hm574 hm582]
                      show (node (node p3820 p3820) p3823) = (op (op p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823)))) (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))))
                      have hn583 : ¬ c1 p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) := by
                        intro h
                        obtain ⟨p3853, p3854, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn584 : ¬ c2 p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) := by
                        intro h
                        obtain ⟨p3855, p3856, p3857, p3858, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn585 : ¬ c3 p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) := by
                        intro h
                        obtain ⟨p3859, p3860, p3861, p3862, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn586 : ¬ c4 p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) := by
                        intro h
                        obtain ⟨p3863, p3864, p3865, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn583 hn584 hn585 hn586]
                      show (node (node p3820 p3820) p3823) = (op (node p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823)))) (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))))
                      have hy587 : c1 (node p3820 (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823)))) (node p3820 (node (node (node (node p3820 p3820) p3823) (node (node p3820 p3820) p3823)) (node (node p3820 p3820) p3823))) := c1_intro p3820 p3823
                      rw [op_c1 hy587]
                      show (node (node p3820 p3820) p3823) = (node (node p3820 p3820) p3823)
                      rfl
                    · by_cases hm588 : c3 v1 (node (node v0 v0) p3729)
                      · obtain ⟨p3868, p3869, p3870, p3871, ea588, eb588⟩ := c3_elim hm588
                        have e588_0 : (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) = v1 := by grind
                        subst e588_0
                        have e588_1 : (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))) = p3729 := by grind
                        subst e588_1
                        have e588_2 : (node v0 v0) = p3869 := by grind
                        subst e588_2
                        rw [op_c3 hm574 hm582 hm588]
                        show v0 = (op (op p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871)))))) (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))))
                        have hn589 : ¬ c1 p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3905, p3906, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn590 : ¬ c2 p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3907, p3908, p3909, p3910, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn591 : ¬ c3 p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3911, p3912, p3913, p3914, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn592 : ¬ c4 p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3915, p3916, p3917, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn589 hn590 hn591 hn592]
                        show v0 = (op (node p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871)))))) (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))))
                        have hn593 : ¬ c1 (node p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871)))))) (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3918, p3919, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn594 : ¬ c2 (node p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871)))))) (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := by
                          intro h
                          obtain ⟨p3920, p3921, p3922, p3923, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy595 : c3 (node p3870 (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871)))))) (node p3868 (node (node v0 v0) (node (node p3870 p3870) (node (node p3868 p3868) (node (node (node v0 v0) (node v0 v0)) p3871))))) := c3_intro p3870 p3868 v0 (node (node (node v0 v0) (node v0 v0)) p3871)
                        rw [op_c3 hn593 hn594 hy595]
                        show v0 = v0
                        rfl
                      · by_cases hm596 : c4 v1 (node (node v0 v0) p3729)
                        · obtain ⟨p3928, p3929, p3930, ea596, eb596⟩ := c4_elim hm596
                          have e596_0 : (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) = v1 := by grind
                          subst e596_0
                          have e596_1 : (node (node v0 v0) p3729) = p3928 := by grind
                          subst e596_1
                          rw [op_c4 hm574 hm582 hm588 hm596]
                          show v0 = (op (op p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729))) (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)))
                          have hn597 : ¬ c1 p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := by
                            intro h
                            obtain ⟨p3967, p3968, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn598 : ¬ c2 p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := by
                            intro h
                            obtain ⟨p3969, p3970, p3971, p3972, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn599 : ¬ c3 p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := by
                            intro h
                            obtain ⟨p3973, p3974, p3975, p3976, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn600 : ¬ c4 p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := by
                            intro h
                            obtain ⟨p3977, p3978, p3979, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn597 hn598 hn599 hn600]
                          show v0 = (op (node p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729))) (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)))
                          have hn601 : ¬ c1 (node p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729))) (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := by
                            intro h
                            obtain ⟨p3980, p3981, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy602 : c2 (node p3929 (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729))) (node (node (node (node v0 v0) p3729) (node (node p3929 p3929) p3930)) (node (node v0 v0) p3729)) := c2_intro p3929 v0 p3729 p3930
                          rw [op_c2 hn601 hy602]
                          show v0 = v0
                          rfl
                        · rw [op_free hm574 hm582 hm588 hm596]
                          show v0 = (op (op (node v1 (node (node v0 v0) p3729)) v1) v1)
                          have hn603 : ¬ c1 (node v1 (node (node v0 v0) p3729)) v1 := by
                            intro h
                            obtain ⟨p3986, p3987, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn604 : ¬ c2 (node v1 (node (node v0 v0) p3729)) v1 := by
                            intro h
                            obtain ⟨p3988, p3989, p3990, p3991, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn605 : ¬ c3 (node v1 (node (node v0 v0) p3729)) v1 := by
                            intro h
                            obtain ⟨p3992, p3993, p3994, p3995, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn606 : ¬ c4 (node v1 (node (node v0 v0) p3729)) v1 := by
                            intro h
                            obtain ⟨p3996, p3997, p3998, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn603 hn604 hn605 hn606]
                          show v0 = (op (node (node v1 (node (node v0 v0) p3729)) v1) v1)
                          have hn607 : ¬ c1 (node (node v1 (node (node v0 v0) p3729)) v1) v1 := by
                            intro h
                            obtain ⟨p3999, p4000, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn608 : ¬ c2 (node (node v1 (node (node v0 v0) p3729)) v1) v1 := by
                            intro h
                            obtain ⟨p4001, p4002, p4003, p4004, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn609 : ¬ c3 (node (node v1 (node (node v0 v0) p3729)) v1) v1 := by
                            intro h
                            obtain ⟨p4005, p4006, p4007, p4008, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy610 : c4 (node (node v1 (node (node v0 v0) p3729)) v1) v1 := c4_intro v1 v0 p3729
                          rw [op_c4 hn607 hn608 hn609 hy610]
                          show v0 = v0
                          rfl
                · rw [op_free hm507 hm529 hm552 hm569]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 v1) v3))) v1) v1)
                  have hn611 : ¬ c1 (node v0 v0) (node (node v2 v1) v3) := by
                    intro h
                    obtain ⟨p4012, p4013, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn612 : ¬ c2 (node v0 v0) (node (node v2 v1) v3) := by
                    intro h
                    obtain ⟨p4014, p4015, p4016, p4017, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn613 : ¬ c3 (node v0 v0) (node (node v2 v1) v3) := by
                    intro h
                    obtain ⟨p4018, p4019, p4020, p4021, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn614 : ¬ c4 (node v0 v0) (node (node v2 v1) v3) := by
                    intro h
                    obtain ⟨p4022, p4023, p4024, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn611 hn612 hn613 hn614]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1)
                  have hn615 : ¬ c1 v1 (node (node v0 v0) (node (node v2 v1) v3)) := by
                    intro h
                    obtain ⟨p4025, p4026, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn616 : ¬ c2 v1 (node (node v0 v0) (node (node v2 v1) v3)) := by
                    intro h
                    obtain ⟨p4027, p4028, p4029, p4030, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn617 : ¬ c3 v1 (node (node v0 v0) (node (node v2 v1) v3)) := by
                    intro h
                    obtain ⟨p4031, p4032, p4033, p4034, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn618 : ¬ c4 v1 (node (node v0 v0) (node (node v2 v1) v3)) := by
                    intro h
                    obtain ⟨p4035, p4036, p4037, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn615 hn616 hn617 hn618]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1)
                  have hn619 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1 := by
                    intro h
                    obtain ⟨p4038, p4039, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn620 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1 := by
                    intro h
                    obtain ⟨p4040, p4041, p4042, p4043, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn621 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1 := by
                    intro h
                    obtain ⟨p4044, p4045, p4046, p4047, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn622 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1 := by
                    intro h
                    obtain ⟨p4048, p4049, p4050, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn619 hn620 hn621 hn622]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1)
                  have hn623 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1 := by
                    intro h
                    obtain ⟨p4051, p4052, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn624 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1 := by
                    intro h
                    obtain ⟨p4053, p4054, p4055, p4056, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn625 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1 := by
                    intro h
                    obtain ⟨p4057, p4058, p4059, p4060, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy626 : c4 (node (node v1 (node (node v0 v0) (node (node v2 v1) v3))) v1) v1 := c4_intro v1 v0 (node (node v2 v1) v3)
                  rw [op_c4 hn623 hn624 hn625 hy626]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A0bec1f0662

#print axioms MDLab.TermModel.A0bec1f0662.law
