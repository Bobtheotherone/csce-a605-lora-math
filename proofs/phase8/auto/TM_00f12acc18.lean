/-!
# A term model for  x = ((y*((x*x)*(y*(z*x))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A00f12acc18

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op v2 v0)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op v2 v0)))) v1) v1)
  by_cases hm5 : c1 v2 v0
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v0 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (op v1 (node (node p1013 p1013) p1014)))) v1) v1)
    by_cases hm6 : c1 v1 (node (node p1013 p1013) p1014)
    · obtain ⟨p1017, p1018, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) = v1 := by grind
      subst e6_0
      have e6_1 : (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) = p1014 := by grind
      subst e6_1
      have e6_2 : (node p1013 p1013) = p1017 := by grind
      subst e6_2
      rw [op_c1 hm6]
      show (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) = (op (op (op (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (op (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))
      have hn7 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1021, p1022, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018) := by
        intro h
        obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) = (op (op (op (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))
      have hn11 : ¬ c1 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1034, p1035, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) := by
        intro h
        obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) = (op (op (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))
      have hn15 : ¬ c1 (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1053, p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c4 (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) = (op (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))
      have hn19 : ¬ c1 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c3 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy22 : c4 (node (node (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) := c4_intro (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)
      rw [op_c4 hn19 hn20 hn21 hy22]
      show (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))))) = (node p1013 (node (node (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) p1018) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)) (node (node (node p1013 p1013) (node p1013 p1013)) p1018)))))
      rfl
    · by_cases hm23 : c2 v1 (node (node p1013 p1013) p1014)
      · obtain ⟨p1073, p1074, p1075, p1076, ea23, eb23⟩ := c2_elim hm23
        have e23_0 : (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) = v1 := by grind
        subst e23_0
        have e23_1 : (node (node p1073 p1073) p1076) = p1013 := by grind
        subst e23_1
        have e23_2 : (node (node p1073 p1073) p1076) = p1014 := by grind
        subst e23_2
        have e23_3 : p1073 = p1074 := by grind
        subst e23_3
        have e23_4 : p1076 = p1075 := by grind
        subst e23_4
        rw [op_c2 hm6 hm23]
        show (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) = (op (op (op (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (op (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))
        have hn24 : ¬ c1 (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073 := by
          intro h
          obtain ⟨p1083, p1084, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c2 (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073 := by
          intro h
          obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c3 (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073 := by
          intro h
          obtain ⟨p1089, p1090, p1091, p1092, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c4 (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073 := by
          intro h
          obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn24 hn25 hn26 hn27]
        show (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) = (op (op (op (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))
        have hn28 : ¬ c1 (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073) := by
          intro h
          obtain ⟨p1096, p1097, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c2 (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073) := by
          intro h
          obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c3 (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073) := by
          intro h
          obtain ⟨p1102, p1103, p1104, p1105, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c4 (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073) := by
          intro h
          obtain ⟨p1106, p1107, p1108, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn28 hn29 hn30 hn31]
        show (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) = (op (op (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))
        have hn32 : ¬ c1 (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1109, p1110, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1115, p1116, p1117, p1118, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1119, p1120, p1121, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35]
        show (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) = (op (node (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))
        have hn36 : ¬ c1 (node (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1122, p1123, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1124, p1125, p1126, p1127, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c3 (node (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := by
          intro h
          obtain ⟨p1128, p1129, p1130, p1131, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy39 : c4 (node (node (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))) p1073)) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) := c4_intro (node p1073 (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) p1073
        rw [op_c4 hn36 hn37 hn38 hy39]
        show (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)))) = (node (node (node p1073 p1073) p1076) (node (node (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076)) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))) (node (node (node (node p1073 p1073) p1076) (node (node p1073 p1073) p1076)) (node (node p1073 p1073) p1076))))
        rfl
      · by_cases hm40 : c3 v1 (node (node p1013 p1013) p1014)
        · obtain ⟨p1135, p1136, p1137, p1138, ea40, eb40⟩ := c3_elim hm40
          have e40_0 : (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) = v1 := by grind
          subst e40_0
          have e40_1 : (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))) = p1014 := by grind
          subst e40_1
          have e40_2 : (node p1013 p1013) = p1136 := by grind
          subst e40_2
          rw [op_c3 hm6 hm23 hm40]
          show (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) = (op (op (op (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (op (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))
          have hn41 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137 := by
            intro h
            obtain ⟨p1149, p1150, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137 := by
            intro h
            obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137 := by
            intro h
            obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137 := by
            intro h
            obtain ⟨p1159, p1160, p1161, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn41 hn42 hn43 hn44]
          show (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) = (op (op (op (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))
          have hn45 : ¬ c1 (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137) := by
            intro h
            obtain ⟨p1162, p1163, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137) := by
            intro h
            obtain ⟨p1164, p1165, p1166, p1167, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137) := by
            intro h
            obtain ⟨p1168, p1169, p1170, p1171, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137) := by
            intro h
            obtain ⟨p1172, p1173, p1174, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48]
          show (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) = (op (op (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))
          have hn49 : ¬ c1 (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1175, p1176, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c3 (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1181, p1182, p1183, p1184, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c4 (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50 hn51 hn52]
          show (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) = (op (node (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))
          have hn53 : ¬ c1 (node (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1188, p1189, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 (node (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 (node (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := by
            intro h
            obtain ⟨p1194, p1195, p1196, p1197, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy56 : c4 (node (node (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))) p1137)) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) := c4_intro (node p1135 (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) p1137
          rw [op_c4 hn53 hn54 hn55 hy56]
          show (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))))) = (node p1013 (node (node (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138)))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))) (node (node p1013 p1013) (node (node p1137 p1137) (node (node p1135 p1135) (node (node (node p1013 p1013) (node p1013 p1013)) p1138))))))
          rfl
        · by_cases hm57 : c4 v1 (node (node p1013 p1013) p1014)
          · obtain ⟨p1201, p1202, p1203, ea57, eb57⟩ := c4_elim hm57
            have e57_0 : (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) = v1 := by grind
            subst e57_0
            have e57_1 : (node (node p1013 p1013) p1014) = p1201 := by grind
            subst e57_1
            rw [op_c4 hm6 hm23 hm40 hm57]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)))
            have hn58 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202 := by
              intro h
              obtain ⟨p1217, p1218, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn59 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202 := by
              intro h
              obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn60 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202 := by
              intro h
              obtain ⟨p1223, p1224, p1225, p1226, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn61 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202 := by
              intro h
              obtain ⟨p1227, p1228, p1229, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn58 hn59 hn60 hn61]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)))
            have hn62 : ¬ c1 (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202) := by
              intro h
              obtain ⟨p1230, p1231, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn63 : ¬ c2 (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202) := by
              intro h
              obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn64 : ¬ c3 (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202) := by
              intro h
              obtain ⟨p1236, p1237, p1238, p1239, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn65 : ¬ c4 (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202) := by
              intro h
              obtain ⟨p1240, p1241, p1242, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn62 hn63 hn64 hn65]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)))
            have hn66 : ¬ c1 (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1243, p1244, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn67 : ¬ c2 (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1245, p1246, p1247, p1248, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn68 : ¬ c3 (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c4 (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn66 hn67 hn68 hn69]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (node (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)))
            have hn70 : ¬ c1 (node (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1256, p1257, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c2 (node (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1258, p1259, p1260, p1261, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c3 (node (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy73 : c4 (node (node (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1202)) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014))) (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) := c4_intro (node (node (node (node p1013 p1013) p1014) (node (node p1202 p1202) p1203)) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) p1202
            rw [op_c4 hn70 hn71 hn72 hy73]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))
            rfl
          · rw [op_free hm6 hm23 hm40 hm57]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1)
            have hn74 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1269, p1270, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1275, p1276, p1277, p1278, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)) := by
              intro h
              obtain ⟨p1279, p1280, p1281, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn74 hn75 hn76 hn77]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1)
            have hn78 : ¬ c1 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1282, p1283, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c2 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c3 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1288, p1289, p1290, p1291, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c4 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1292, p1293, p1294, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn78 hn79 hn80 hn81]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1)
            have hn82 : ¬ c1 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1 := by
              intro h
              obtain ⟨p1295, p1296, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn83 : ¬ c2 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1 := by
              intro h
              obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c3 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1 := by
              intro h
              obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c4 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1 := by
              intro h
              obtain ⟨p1305, p1306, p1307, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn82 hn83 hn84 hn85]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1)
            have hn86 : ¬ c1 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1 := by
              intro h
              obtain ⟨p1308, p1309, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn87 : ¬ c2 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1 := by
              intro h
              obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn88 : ¬ c3 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1 := by
              intro h
              obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy89 : c4 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node p1013 p1013) p1014)))) v1) v1 := c4_intro v1 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node v1 (node (node p1013 p1013) p1014))
            rw [op_c4 hn86 hn87 hn88 hy89]
            show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))
            rfl
  · by_cases hm90 : c2 v2 v0
    · obtain ⟨p1321, p1322, p1323, p1324, ea90, eb90⟩ := c2_elim hm90
      have e90_0 : (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = v0 := by grind
      subst e90_0
      have e90_1 : (node p1321 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) = v2 := by grind
      subst e90_1
      rw [op_c2 hm5 hm90]
      show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (op v1 (op (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (op v1 p1322))) v1) v1)
      by_cases hm91 : c1 v1 p1322
      · obtain ⟨p1331, p1332, ea91, eb91⟩ := c1_elim hm91
        have e91_0 : (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) = v1 := by grind
        subst e91_0
        have e91_1 : (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) = p1322 := by grind
        subst e91_1
        rw [op_c1 hm91]
        show (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) = (op (op (op (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (op (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))))
        have hn92 : ¬ c1 (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1337, p1338, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c2 (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1339, p1340, p1341, p1342, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c3 (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c4 (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332) := by
          intro h
          obtain ⟨p1347, p1348, p1349, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn92 hn93 hn94 hn95]
        show (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) = (op (op (op (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))))
        have hn96 : ¬ c1 (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1350, p1351, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c2 (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c3 (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c4 (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332)) := by
          intro h
          obtain ⟨p1360, p1361, p1362, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn96 hn97 hn98 hn99]
        show (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) = (op (op (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))))
        have hn100 : ¬ c1 (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1363, p1364, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c2 (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1365, p1366, p1367, p1368, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c3 (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1369, p1370, p1371, p1372, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c4 (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn100 hn101 hn102 hn103]
        show (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) = (op (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))))
        have hn104 : ¬ c1 (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1376, p1377, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn105 : ¬ c2 (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1378, p1379, p1380, p1381, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c3 (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := by
          intro h
          obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy107 : c4 (node (node (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))) (node (node p1331 p1331) p1332))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))))) (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) := c4_intro (node p1331 (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) (node (node p1331 p1331) p1332)
        rw [op_c4 hn104 hn105 hn106 hy107]
        show (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323)) = (node (node (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332))) (node p1331 (node (node (node (node p1331 p1331) p1332) (node (node p1331 p1331) p1332)) (node (node p1331 p1331) p1332)))) p1323))
        rfl
      · by_cases hm108 : c2 v1 p1322
        · obtain ⟨p1389, p1390, p1391, p1392, ea108, eb108⟩ := c2_elim hm108
          have e108_0 : (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) = v1 := by grind
          subst e108_0
          have e108_1 : (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) = p1322 := by grind
          subst e108_1
          rw [op_c2 hm91 hm108]
          show (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) = (op (op (op (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (op (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))))
          have hn109 : ¬ c1 (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390 := by
            intro h
            obtain ⟨p1401, p1402, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c2 (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390 := by
            intro h
            obtain ⟨p1403, p1404, p1405, p1406, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c3 (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390 := by
            intro h
            obtain ⟨p1407, p1408, p1409, p1410, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c4 (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390 := by
            intro h
            obtain ⟨p1411, p1412, p1413, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn109 hn110 hn111 hn112]
          show (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) = (op (op (op (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))))
          have hn113 : ¬ c1 (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390) := by
            intro h
            obtain ⟨p1414, p1415, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c2 (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390) := by
            intro h
            obtain ⟨p1416, p1417, p1418, p1419, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c3 (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390) := by
            intro h
            obtain ⟨p1420, p1421, p1422, p1423, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c4 (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390) := by
            intro h
            obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn113 hn114 hn115 hn116]
          show (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) = (op (op (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))))
          have hn117 : ¬ c1 (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1427, p1428, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c2 (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1429, p1430, p1431, p1432, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn119 : ¬ c3 (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1433, p1434, p1435, p1436, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c4 (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn117 hn118 hn119 hn120]
          show (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) = (op (node (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))))
          have hn121 : ¬ c1 (node (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1440, p1441, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c2 (node (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c3 (node (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := by
            intro h
            obtain ⟨p1446, p1447, p1448, p1449, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy124 : c4 (node (node (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))) p1390)) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)))) (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) := c4_intro (node p1389 (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) p1390
          rw [op_c4 hn121 hn122 hn123 hy124]
          show (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323)) = (node (node (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323) (node (node p1321 p1321) p1324)) (node (node (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391)) (node (node (node (node p1390 p1390) p1391) (node (node p1389 p1389) p1392)) (node (node p1390 p1390) p1391))) p1323))
          rfl
        · by_cases hm125 : c3 v1 p1322
          · obtain ⟨p1453, p1454, p1455, p1456, ea125, eb125⟩ := c3_elim hm125
            have e125_0 : (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) = v1 := by grind
            subst e125_0
            have e125_1 : (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) = p1322 := by grind
            subst e125_1
            rw [op_c3 hm91 hm108 hm125]
            show (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) = (op (op (op (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (op (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))))
            have hn126 : ¬ c1 (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455 := by
              intro h
              obtain ⟨p1469, p1470, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn127 : ¬ c2 (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455 := by
              intro h
              obtain ⟨p1471, p1472, p1473, p1474, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn128 : ¬ c3 (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455 := by
              intro h
              obtain ⟨p1475, p1476, p1477, p1478, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn129 : ¬ c4 (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455 := by
              intro h
              obtain ⟨p1479, p1480, p1481, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn126 hn127 hn128 hn129]
            show (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) = (op (op (op (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))))
            have hn130 : ¬ c1 (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455) := by
              intro h
              obtain ⟨p1482, p1483, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn131 : ¬ c2 (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455) := by
              intro h
              obtain ⟨p1484, p1485, p1486, p1487, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn132 : ¬ c3 (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455) := by
              intro h
              obtain ⟨p1488, p1489, p1490, p1491, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn133 : ¬ c4 (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455) := by
              intro h
              obtain ⟨p1492, p1493, p1494, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn130 hn131 hn132 hn133]
            show (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) = (op (op (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))))
            have hn134 : ¬ c1 (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1495, p1496, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c2 (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1497, p1498, p1499, p1500, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c3 (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c4 (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1505, p1506, p1507, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn134 hn135 hn136 hn137]
            show (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) = (op (node (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))))
            have hn138 : ¬ c1 (node (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1508, p1509, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c2 (node (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1510, p1511, p1512, p1513, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c3 (node (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := by
              intro h
              obtain ⟨p1514, p1515, p1516, p1517, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy141 : c4 (node (node (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))) p1455)) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))))) (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) := c4_intro (node p1453 (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) p1455
            rw [op_c4 hn138 hn139 hn140 hy141]
            show (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323)) = (node (node (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323) (node (node p1321 p1321) p1324)) (node (node (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456)))) (node p1454 (node (node p1455 p1455) (node (node p1453 p1453) (node (node p1454 p1454) p1456))))) p1323))
            rfl
          · by_cases hm142 : c4 v1 p1322
            · obtain ⟨p1521, p1522, p1523, ea142, eb142⟩ := c4_elim hm142
              have e142_0 : (node (node p1322 (node (node p1522 p1522) p1523)) p1322) = v1 := by grind
              subst e142_0
              have e142_1 : p1322 = p1521 := by grind
              subst e142_1
              rw [op_c4 hm91 hm108 hm125 hm142]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (op (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (op (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322))
              have hn143 : ¬ c1 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522 := by
                intro h
                obtain ⟨p1539, p1540, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c2 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522 := by
                intro h
                obtain ⟨p1541, p1542, p1543, p1544, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn145 : ¬ c3 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522 := by
                intro h
                obtain ⟨p1545, p1546, p1547, p1548, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c4 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522 := by
                intro h
                obtain ⟨p1549, p1550, p1551, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn143 hn144 hn145 hn146]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (op (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322))
              have hn147 : ¬ c1 (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522) := by
                intro h
                obtain ⟨p1552, p1553, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c2 (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522) := by
                intro h
                obtain ⟨p1554, p1555, p1556, p1557, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn149 : ¬ c3 (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522) := by
                intro h
                obtain ⟨p1558, p1559, p1560, p1561, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn150 : ¬ c4 (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522) := by
                intro h
                obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn147 hn148 hn149 hn150]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322))
              have hn151 : ¬ c1 (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1565, p1566, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn152 : ¬ c2 (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn153 : ¬ c3 (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1571, p1572, p1573, p1574, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn154 : ¬ c4 (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1575, p1576, p1577, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn151 hn152 hn153 hn154]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (node (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322))
              have hn155 : ¬ c1 (node (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1578, p1579, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn156 : ¬ c2 (node (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn157 : ¬ c3 (node (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := by
                intro h
                obtain ⟨p1584, p1585, p1586, p1587, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy158 : c4 (node (node (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) p1522)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322)) (node (node p1322 (node (node p1522 p1522) p1523)) p1322) := c4_intro (node (node p1322 (node (node p1522 p1522) p1523)) p1322) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) p1522
              rw [op_c4 hn155 hn156 hn157 hy158]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))
              rfl
            · rw [op_free hm91 hm108 hm125 hm142]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (op v1 (op (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1)
              have hn159 : ¬ c1 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322) := by
                intro h
                obtain ⟨p1591, p1592, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn160 : ¬ c2 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322) := by
                intro h
                obtain ⟨p1593, p1594, p1595, p1596, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn161 : ¬ c3 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322) := by
                intro h
                obtain ⟨p1597, p1598, p1599, p1600, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn162 : ¬ c4 (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322) := by
                intro h
                obtain ⟨p1601, p1602, p1603, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn159 hn160 hn161 hn162]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (op v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1)
              have hn163 : ¬ c1 v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322)) := by
                intro h
                obtain ⟨p1604, p1605, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn164 : ¬ c2 v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322)) := by
                intro h
                obtain ⟨p1606, p1607, p1608, p1609, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn165 : ¬ c3 v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322)) := by
                intro h
                obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn166 : ¬ c4 v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322)) := by
                intro h
                obtain ⟨p1614, p1615, p1616, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn163 hn164 hn165 hn166]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (op (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1)
              have hn167 : ¬ c1 (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1 := by
                intro h
                obtain ⟨p1617, p1618, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn168 : ¬ c2 (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1 := by
                intro h
                obtain ⟨p1619, p1620, p1621, p1622, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn169 : ¬ c3 (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1 := by
                intro h
                obtain ⟨p1623, p1624, p1625, p1626, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn170 : ¬ c4 (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1 := by
                intro h
                obtain ⟨p1627, p1628, p1629, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn167 hn168 hn169 hn170]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (op (node (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1)
              have hn171 : ¬ c1 (node (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1 := by
                intro h
                obtain ⟨p1630, p1631, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn172 : ¬ c2 (node (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1 := by
                intro h
                obtain ⟨p1632, p1633, p1634, p1635, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn173 : ¬ c3 (node (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1 := by
                intro h
                obtain ⟨p1636, p1637, p1638, p1639, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy174 : c4 (node (node v1 (node (node (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))) (node v1 p1322))) v1) v1 := c4_intro v1 (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) (node v1 p1322)
              rw [op_c4 hn171 hn172 hn173 hy174]
              show (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323)) = (node (node (node (node p1322 p1322) p1323) (node (node p1321 p1321) p1324)) (node (node p1322 p1322) p1323))
              rfl
    · by_cases hm175 : c3 v2 v0
      · obtain ⟨p1643, p1644, p1645, p1646, ea175, eb175⟩ := c3_elim hm175
        have e175_0 : (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = v0 := by grind
        subst e175_0
        have e175_1 : (node p1643 (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) = v2 := by grind
        subst e175_1
        rw [op_c3 hm5 hm90 hm175]
        show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op v1 (op (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (op v1 p1645))) v1) v1)
        by_cases hm176 : c1 v1 p1645
        · obtain ⟨p1657, p1658, ea176, eb176⟩ := c1_elim hm176
          have e176_0 : (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) = v1 := by grind
          subst e176_0
          have e176_1 : (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) = p1645 := by grind
          subst e176_1
          rw [op_c1 hm176]
          show (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (op (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))))
          have hn177 : ¬ c1 (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658) := by
            intro h
            obtain ⟨p1667, p1668, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c2 (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658) := by
            intro h
            obtain ⟨p1669, p1670, p1671, p1672, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c3 (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658) := by
            intro h
            obtain ⟨p1673, p1674, p1675, p1676, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c4 (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658) := by
            intro h
            obtain ⟨p1677, p1678, p1679, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn177 hn178 hn179 hn180]
          show (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))))
          have hn181 : ¬ c1 (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658)) := by
            intro h
            obtain ⟨p1680, p1681, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c2 (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658)) := by
            intro h
            obtain ⟨p1682, p1683, p1684, p1685, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn183 : ¬ c3 (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658)) := by
            intro h
            obtain ⟨p1686, p1687, p1688, p1689, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn184 : ¬ c4 (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658)) := by
            intro h
            obtain ⟨p1690, p1691, p1692, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn181 hn182 hn183 hn184]
          show (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))))
          have hn185 : ¬ c1 (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1693, p1694, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn186 : ¬ c2 (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1695, p1696, p1697, p1698, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn187 : ¬ c3 (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1699, p1700, p1701, p1702, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn188 : ¬ c4 (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn185 hn186 hn187 hn188]
          show (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (node (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))))
          have hn189 : ¬ c1 (node (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1706, p1707, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn190 : ¬ c2 (node (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1708, p1709, p1710, p1711, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c3 (node (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := by
            intro h
            obtain ⟨p1712, p1713, p1714, p1715, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy192 : c4 (node (node (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node (node p1657 p1657) p1658))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))))) (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) := c4_intro (node p1657 (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node (node p1657 p1657) p1658)
          rw [op_c4 hn189 hn190 hn191 hy192]
          show (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (node p1644 (node (node (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658))) (node p1657 (node (node (node (node p1657 p1657) p1658) (node (node p1657 p1657) p1658)) (node (node p1657 p1657) p1658)))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))
          rfl
        · by_cases hm193 : c2 v1 p1645
          · obtain ⟨p1719, p1720, p1721, p1722, ea193, eb193⟩ := c2_elim hm193
            have e193_0 : (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) = v1 := by grind
            subst e193_0
            have e193_1 : (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) = p1645 := by grind
            subst e193_1
            rw [op_c2 hm176 hm193]
            show (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (op (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))))
            have hn194 : ¬ c1 (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720 := by
              intro h
              obtain ⟨p1735, p1736, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn195 : ¬ c2 (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720 := by
              intro h
              obtain ⟨p1737, p1738, p1739, p1740, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c3 (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720 := by
              intro h
              obtain ⟨p1741, p1742, p1743, p1744, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn197 : ¬ c4 (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720 := by
              intro h
              obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn194 hn195 hn196 hn197]
            show (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))))
            have hn198 : ¬ c1 (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720) := by
              intro h
              obtain ⟨p1748, p1749, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn199 : ¬ c2 (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720) := by
              intro h
              obtain ⟨p1750, p1751, p1752, p1753, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn200 : ¬ c3 (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720) := by
              intro h
              obtain ⟨p1754, p1755, p1756, p1757, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn201 : ¬ c4 (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720) := by
              intro h
              obtain ⟨p1758, p1759, p1760, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn198 hn199 hn200 hn201]
            show (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))))
            have hn202 : ¬ c1 (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1761, p1762, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn203 : ¬ c2 (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn204 : ¬ c3 (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1767, p1768, p1769, p1770, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn205 : ¬ c4 (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1771, p1772, p1773, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn202 hn203 hn204 hn205]
            show (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (node (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))))
            have hn206 : ¬ c1 (node (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1774, p1775, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn207 : ¬ c2 (node (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1776, p1777, p1778, p1779, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn208 : ¬ c3 (node (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := by
              intro h
              obtain ⟨p1780, p1781, p1782, p1783, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy209 : c4 (node (node (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1720)) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)))) (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) := c4_intro (node p1719 (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) p1720
            rw [op_c4 hn206 hn207 hn208 hy209]
            show (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (node p1644 (node (node (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721)) (node (node (node (node p1720 p1720) p1721) (node (node p1719 p1719) p1722)) (node (node p1720 p1720) p1721))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))
            rfl
          · by_cases hm210 : c3 v1 p1645
            · obtain ⟨p1787, p1788, p1789, p1790, ea210, eb210⟩ := c3_elim hm210
              have e210_0 : (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) = v1 := by grind
              subst e210_0
              have e210_1 : (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) = p1645 := by grind
              subst e210_1
              rw [op_c3 hm176 hm193 hm210]
              show (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (op (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))))
              have hn211 : ¬ c1 (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789 := by
                intro h
                obtain ⟨p1807, p1808, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c2 (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789 := by
                intro h
                obtain ⟨p1809, p1810, p1811, p1812, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn213 : ¬ c3 (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789 := by
                intro h
                obtain ⟨p1813, p1814, p1815, p1816, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn214 : ¬ c4 (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789 := by
                intro h
                obtain ⟨p1817, p1818, p1819, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn211 hn212 hn213 hn214]
              show (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))))
              have hn215 : ¬ c1 (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789) := by
                intro h
                obtain ⟨p1820, p1821, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn216 : ¬ c2 (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789) := by
                intro h
                obtain ⟨p1822, p1823, p1824, p1825, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn217 : ¬ c3 (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789) := by
                intro h
                obtain ⟨p1826, p1827, p1828, p1829, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn218 : ¬ c4 (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789) := by
                intro h
                obtain ⟨p1830, p1831, p1832, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn215 hn216 hn217 hn218]
              show (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))))
              have hn219 : ¬ c1 (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1833, p1834, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn220 : ¬ c2 (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1835, p1836, p1837, p1838, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn221 : ¬ c3 (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1839, p1840, p1841, p1842, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c4 (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1843, p1844, p1845, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn219 hn220 hn221 hn222]
              show (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (node (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))))
              have hn223 : ¬ c1 (node (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1846, p1847, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn224 : ¬ c2 (node (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn225 : ¬ c3 (node (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := by
                intro h
                obtain ⟨p1852, p1853, p1854, p1855, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy226 : c4 (node (node (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1789)) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))))) (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) := c4_intro (node p1787 (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) p1789
              rw [op_c4 hn223 hn224 hn225 hy226]
              show (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (node p1644 (node (node (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790)))) (node p1788 (node (node p1789 p1789) (node (node p1787 p1787) (node (node p1788 p1788) p1790))))) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))
              rfl
            · by_cases hm227 : c4 v1 p1645
              · obtain ⟨p1859, p1860, p1861, ea227, eb227⟩ := c4_elim hm227
                have e227_0 : (node (node p1645 (node (node p1860 p1860) p1861)) p1645) = v1 := by grind
                subst e227_0
                have e227_1 : p1645 = p1859 := by grind
                subst e227_1
                rw [op_c4 hm176 hm193 hm210 hm227]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (op (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645))
                have hn228 : ¬ c1 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860 := by
                  intro h
                  obtain ⟨p1881, p1882, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn229 : ¬ c2 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860 := by
                  intro h
                  obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn230 : ¬ c3 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860 := by
                  intro h
                  obtain ⟨p1887, p1888, p1889, p1890, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn231 : ¬ c4 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860 := by
                  intro h
                  obtain ⟨p1891, p1892, p1893, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn228 hn229 hn230 hn231]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645))
                have hn232 : ¬ c1 (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860) := by
                  intro h
                  obtain ⟨p1894, p1895, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn233 : ¬ c2 (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860) := by
                  intro h
                  obtain ⟨p1896, p1897, p1898, p1899, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn234 : ¬ c3 (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860) := by
                  intro h
                  obtain ⟨p1900, p1901, p1902, p1903, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn235 : ¬ c4 (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860) := by
                  intro h
                  obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn232 hn233 hn234 hn235]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645))
                have hn236 : ¬ c1 (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1907, p1908, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn237 : ¬ c2 (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1909, p1910, p1911, p1912, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn238 : ¬ c3 (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1913, p1914, p1915, p1916, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn239 : ¬ c4 (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1917, p1918, p1919, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn236 hn237 hn238 hn239]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (node (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645))
                have hn240 : ¬ c1 (node (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1920, p1921, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn241 : ¬ c2 (node (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1922, p1923, p1924, p1925, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn242 : ¬ c3 (node (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := by
                  intro h
                  obtain ⟨p1926, p1927, p1928, p1929, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy243 : c4 (node (node (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) p1860)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645)) (node (node p1645 (node (node p1860 p1860) p1861)) p1645) := c4_intro (node (node p1645 (node (node p1860 p1860) p1861)) p1645) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) p1860
                rw [op_c4 hn240 hn241 hn242 hy243]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))
                rfl
              · rw [op_free hm176 hm193 hm210 hm227]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op v1 (op (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1)
                have hn244 : ¬ c1 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645) := by
                  intro h
                  obtain ⟨p1933, p1934, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn245 : ¬ c2 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645) := by
                  intro h
                  obtain ⟨p1935, p1936, p1937, p1938, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn246 : ¬ c3 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645) := by
                  intro h
                  obtain ⟨p1939, p1940, p1941, p1942, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn247 : ¬ c4 (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645) := by
                  intro h
                  obtain ⟨p1943, p1944, p1945, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn244 hn245 hn246 hn247]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (op v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1)
                have hn248 : ¬ c1 v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645)) := by
                  intro h
                  obtain ⟨p1946, p1947, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn249 : ¬ c2 v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645)) := by
                  intro h
                  obtain ⟨p1948, p1949, p1950, p1951, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn250 : ¬ c3 v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645)) := by
                  intro h
                  obtain ⟨p1952, p1953, p1954, p1955, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn251 : ¬ c4 v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645)) := by
                  intro h
                  obtain ⟨p1956, p1957, p1958, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn248 hn249 hn250 hn251]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (op (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1)
                have hn252 : ¬ c1 (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1 := by
                  intro h
                  obtain ⟨p1959, p1960, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn253 : ¬ c2 (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1 := by
                  intro h
                  obtain ⟨p1961, p1962, p1963, p1964, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn254 : ¬ c3 (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1 := by
                  intro h
                  obtain ⟨p1965, p1966, p1967, p1968, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn255 : ¬ c4 (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1 := by
                  intro h
                  obtain ⟨p1969, p1970, p1971, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn252 hn253 hn254 hn255]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (op (node (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1)
                have hn256 : ¬ c1 (node (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1 := by
                  intro h
                  obtain ⟨p1972, p1973, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn257 : ¬ c2 (node (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1 := by
                  intro h
                  obtain ⟨p1974, p1975, p1976, p1977, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn258 : ¬ c3 (node (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1 := by
                  intro h
                  obtain ⟨p1978, p1979, p1980, p1981, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy259 : c4 (node (node v1 (node (node (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))) (node v1 p1645))) v1) v1 := c4_intro v1 (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) (node v1 p1645)
                rw [op_c4 hn256 hn257 hn258 hy259]
                show (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646)))) = (node p1644 (node (node p1645 p1645) (node (node p1643 p1643) (node (node p1644 p1644) p1646))))
                rfl
      · by_cases hm260 : c4 v2 v0
        · obtain ⟨p1985, p1986, p1987, ea260, eb260⟩ := c4_elim hm260
          have e260_0 : (node (node v0 (node (node p1986 p1986) p1987)) v0) = v2 := by grind
          subst e260_0
          have e260_1 : v0 = p1985 := by grind
          subst e260_1
          rw [op_c4 hm5 hm90 hm175 hm260]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 p1986))) v1) v1)
          by_cases hm261 : c1 v1 p1986
          · obtain ⟨p2001, p2002, ea261, eb261⟩ := c1_elim hm261
            have e261_0 : (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) = v1 := by grind
            subst e261_0
            have e261_1 : (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))) = p1986 := by grind
            subst e261_1
            rw [op_c1 hm261]
            show v0 = (op (op (op (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (op (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))))
            have hn262 : ¬ c1 (node v0 v0) (node (node p2001 p2001) p2002) := by
              intro h
              obtain ⟨p2015, p2016, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn263 : ¬ c2 (node v0 v0) (node (node p2001 p2001) p2002) := by
              intro h
              obtain ⟨p2017, p2018, p2019, p2020, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn264 : ¬ c3 (node v0 v0) (node (node p2001 p2001) p2002) := by
              intro h
              obtain ⟨p2021, p2022, p2023, p2024, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn265 : ¬ c4 (node v0 v0) (node (node p2001 p2001) p2002) := by
              intro h
              obtain ⟨p2025, p2026, p2027, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn262 hn263 hn264 hn265]
            show v0 = (op (op (op (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))))
            have hn266 : ¬ c1 (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002)) := by
              intro h
              obtain ⟨p2028, p2029, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn267 : ¬ c2 (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002)) := by
              intro h
              obtain ⟨p2030, p2031, p2032, p2033, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn268 : ¬ c3 (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002)) := by
              intro h
              obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn269 : ¬ c4 (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002)) := by
              intro h
              obtain ⟨p2038, p2039, p2040, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn266 hn267 hn268 hn269]
            show v0 = (op (op (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))))
            have hn270 : ¬ c1 (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2041, p2042, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn271 : ¬ c2 (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2043, p2044, p2045, p2046, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn272 : ¬ c3 (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2047, p2048, p2049, p2050, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn273 : ¬ c4 (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2051, p2052, p2053, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn270 hn271 hn272 hn273]
            show v0 = (op (node (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))))
            have hn274 : ¬ c1 (node (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2054, p2055, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn275 : ¬ c2 (node (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2056, p2057, p2058, p2059, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn276 : ¬ c3 (node (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := by
              intro h
              obtain ⟨p2060, p2061, p2062, p2063, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy277 : c4 (node (node (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) (node (node v0 v0) (node (node p2001 p2001) p2002))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002))))) (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) := c4_intro (node p2001 (node p2001 (node (node (node (node p2001 p2001) p2002) (node (node p2001 p2001) p2002)) (node (node p2001 p2001) p2002)))) v0 (node (node p2001 p2001) p2002)
            rw [op_c4 hn274 hn275 hn276 hy277]
            show v0 = v0
            rfl
          · by_cases hm278 : c2 v1 p1986
            · obtain ⟨p2067, p2068, p2069, p2070, ea278, eb278⟩ := c2_elim hm278
              have e278_0 : (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) = v1 := by grind
              subst e278_0
              have e278_1 : (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)) = p1986 := by grind
              subst e278_1
              rw [op_c2 hm261 hm278]
              show v0 = (op (op (op (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (op (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))))
              have hn279 : ¬ c1 (node v0 v0) p2068 := by
                intro h
                obtain ⟨p2087, p2088, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c2 (node v0 v0) p2068 := by
                intro h
                obtain ⟨p2089, p2090, p2091, p2092, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c3 (node v0 v0) p2068 := by
                intro h
                obtain ⟨p2093, p2094, p2095, p2096, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c4 (node v0 v0) p2068 := by
                intro h
                obtain ⟨p2097, p2098, p2099, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn279 hn280 hn281 hn282]
              show v0 = (op (op (op (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))))
              have hn283 : ¬ c1 (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068) := by
                intro h
                obtain ⟨p2100, p2101, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c2 (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068) := by
                intro h
                obtain ⟨p2102, p2103, p2104, p2105, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn285 : ¬ c3 (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068) := by
                intro h
                obtain ⟨p2106, p2107, p2108, p2109, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn286 : ¬ c4 (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068) := by
                intro h
                obtain ⟨p2110, p2111, p2112, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn283 hn284 hn285 hn286]
              show v0 = (op (op (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))))
              have hn287 : ¬ c1 (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2113, p2114, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn288 : ¬ c2 (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2115, p2116, p2117, p2118, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn289 : ¬ c3 (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2119, p2120, p2121, p2122, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn290 : ¬ c4 (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn287 hn288 hn289 hn290]
              show v0 = (op (node (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))))
              have hn291 : ¬ c1 (node (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2126, p2127, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn292 : ¬ c2 (node (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2128, p2129, p2130, p2131, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn293 : ¬ c3 (node (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := by
                intro h
                obtain ⟨p2132, p2133, p2134, p2135, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy294 : c4 (node (node (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) (node (node v0 v0) p2068)) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069)))) (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) := c4_intro (node p2067 (node (node (node (node p2068 p2068) p2069) (node (node p2067 p2067) p2070)) (node (node p2068 p2068) p2069))) v0 p2068
              rw [op_c4 hn291 hn292 hn293 hy294]
              show v0 = v0
              rfl
            · by_cases hm295 : c3 v1 p1986
              · obtain ⟨p2139, p2140, p2141, p2142, ea295, eb295⟩ := c3_elim hm295
                have e295_0 : (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) = v1 := by grind
                subst e295_0
                have e295_1 : (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))) = p1986 := by grind
                subst e295_1
                rw [op_c3 hm261 hm278 hm295]
                show v0 = (op (op (op (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (op (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))))
                have hn296 : ¬ c1 (node v0 v0) p2141 := by
                  intro h
                  obtain ⟨p2163, p2164, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn297 : ¬ c2 (node v0 v0) p2141 := by
                  intro h
                  obtain ⟨p2165, p2166, p2167, p2168, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn298 : ¬ c3 (node v0 v0) p2141 := by
                  intro h
                  obtain ⟨p2169, p2170, p2171, p2172, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn299 : ¬ c4 (node v0 v0) p2141 := by
                  intro h
                  obtain ⟨p2173, p2174, p2175, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn296 hn297 hn298 hn299]
                show v0 = (op (op (op (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))))
                have hn300 : ¬ c1 (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141) := by
                  intro h
                  obtain ⟨p2176, p2177, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn301 : ¬ c2 (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141) := by
                  intro h
                  obtain ⟨p2178, p2179, p2180, p2181, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn302 : ¬ c3 (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141) := by
                  intro h
                  obtain ⟨p2182, p2183, p2184, p2185, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn303 : ¬ c4 (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141) := by
                  intro h
                  obtain ⟨p2186, p2187, p2188, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn300 hn301 hn302 hn303]
                show v0 = (op (op (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))))
                have hn304 : ¬ c1 (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2189, p2190, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn305 : ¬ c2 (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2191, p2192, p2193, p2194, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn306 : ¬ c3 (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2195, p2196, p2197, p2198, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn307 : ¬ c4 (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2199, p2200, p2201, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn304 hn305 hn306 hn307]
                show v0 = (op (node (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))))
                have hn308 : ¬ c1 (node (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2202, p2203, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn309 : ¬ c2 (node (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2204, p2205, p2206, p2207, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn310 : ¬ c3 (node (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := by
                  intro h
                  obtain ⟨p2208, p2209, p2210, p2211, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy311 : c4 (node (node (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) (node (node v0 v0) p2141)) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142)))))) (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) := c4_intro (node p2139 (node p2140 (node (node p2141 p2141) (node (node p2139 p2139) (node (node p2140 p2140) p2142))))) v0 p2141
                rw [op_c4 hn308 hn309 hn310 hy311]
                show v0 = v0
                rfl
              · by_cases hm312 : c4 v1 p1986
                · obtain ⟨p2215, p2216, p2217, ea312, eb312⟩ := c4_elim hm312
                  have e312_0 : (node (node p1986 (node (node p2216 p2216) p2217)) p1986) = v1 := by grind
                  subst e312_0
                  have e312_1 : p1986 = p2215 := by grind
                  subst e312_1
                  rw [op_c4 hm261 hm278 hm295 hm312]
                  show v0 = (op (op (op (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (op (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986))
                  have hn313 : ¬ c1 (node v0 v0) p2216 := by
                    intro h
                    obtain ⟨p2241, p2242, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn314 : ¬ c2 (node v0 v0) p2216 := by
                    intro h
                    obtain ⟨p2243, p2244, p2245, p2246, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn315 : ¬ c3 (node v0 v0) p2216 := by
                    intro h
                    obtain ⟨p2247, p2248, p2249, p2250, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn316 : ¬ c4 (node v0 v0) p2216 := by
                    intro h
                    obtain ⟨p2251, p2252, p2253, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn313 hn314 hn315 hn316]
                  show v0 = (op (op (op (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986))
                  have hn317 : ¬ c1 (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216) := by
                    intro h
                    obtain ⟨p2254, p2255, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn318 : ¬ c2 (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216) := by
                    intro h
                    obtain ⟨p2256, p2257, p2258, p2259, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn319 : ¬ c3 (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216) := by
                    intro h
                    obtain ⟨p2260, p2261, p2262, p2263, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm320 : c4 (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)
                  · obtain ⟨p2264, p2265, p2266, ea320, eb320⟩ := c4_elim hm320
                    have e320_0 : (node (node v0 v0) p2216) = p1986 := by grind
                    subst e320_0
                    have e320_1 : (node (node v0 v0) p2216) = p2264 := by grind
                    subst e320_1
                    have e320_2 : p2216 = p2265 := by grind
                    subst e320_2
                    have e320_3 : p2217 = p2266 := by grind
                    subst e320_3
                    rw [op_c4 hn317 hn318 hn319 hm320]
                    show v0 = (op (op p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216))) (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)))
                    have hn321 : ¬ c1 p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := by
                      intro h
                      obtain ⟨p2290, p2291, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn322 : ¬ c2 p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := by
                      intro h
                      obtain ⟨p2292, p2293, p2294, p2295, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn323 : ¬ c3 p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := by
                      intro h
                      obtain ⟨p2296, p2297, p2298, p2299, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn324 : ¬ c4 p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := by
                      intro h
                      obtain ⟨p2300, p2301, p2302, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn321 hn322 hn323 hn324]
                    show v0 = (op (node p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216))) (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)))
                    have hn325 : ¬ c1 (node p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216))) (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := by
                      intro h
                      obtain ⟨p2303, p2304, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy326 : c2 (node p2216 (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216))) (node (node (node (node v0 v0) p2216) (node (node p2216 p2216) p2217)) (node (node v0 v0) p2216)) := c2_intro p2216 v0 p2216 p2217
                    rw [op_c2 hn325 hy326]
                    show v0 = v0
                    rfl
                  · rw [op_free hn317 hn318 hn319 hm320]
                    show v0 = (op (op (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986))
                    have hn327 : ¬ c1 (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2309, p2310, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn328 : ¬ c2 (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2311, p2312, p2313, p2314, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn329 : ¬ c3 (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2315, p2316, p2317, p2318, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn330 : ¬ c4 (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2319, p2320, p2321, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn327 hn328 hn329 hn330]
                    show v0 = (op (node (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986))
                    have hn331 : ¬ c1 (node (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2322, p2323, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn332 : ¬ c2 (node (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2324, p2325, p2326, p2327, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn333 : ¬ c3 (node (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := by
                      intro h
                      obtain ⟨p2328, p2329, p2330, p2331, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy334 : c4 (node (node (node (node p1986 (node (node p2216 p2216) p2217)) p1986) (node (node v0 v0) p2216)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986)) (node (node p1986 (node (node p2216 p2216) p2217)) p1986) := c4_intro (node (node p1986 (node (node p2216 p2216) p2217)) p1986) v0 p2216
                    rw [op_c4 hn331 hn332 hn333 hy334]
                    show v0 = v0
                    rfl
                · rw [op_free hm261 hm278 hm295 hm312]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node v1 p1986))) v1) v1)
                  have hn335 : ¬ c1 (node v0 v0) (node v1 p1986) := by
                    intro h
                    obtain ⟨p2335, p2336, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn336 : ¬ c2 (node v0 v0) (node v1 p1986) := by
                    intro h
                    obtain ⟨p2337, p2338, p2339, p2340, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn337 : ¬ c3 (node v0 v0) (node v1 p1986) := by
                    intro h
                    obtain ⟨p2341, p2342, p2343, p2344, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn338 : ¬ c4 (node v0 v0) (node v1 p1986) := by
                    intro h
                    obtain ⟨p2345, p2346, p2347, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn335 hn336 hn337 hn338]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node v1 p1986))) v1) v1)
                  have hn339 : ¬ c1 v1 (node (node v0 v0) (node v1 p1986)) := by
                    intro h
                    obtain ⟨p2348, p2349, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn340 : ¬ c2 v1 (node (node v0 v0) (node v1 p1986)) := by
                    intro h
                    obtain ⟨p2350, p2351, p2352, p2353, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn341 : ¬ c3 v1 (node (node v0 v0) (node v1 p1986)) := by
                    intro h
                    obtain ⟨p2354, p2355, p2356, p2357, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn342 : ¬ c4 v1 (node (node v0 v0) (node v1 p1986)) := by
                    intro h
                    obtain ⟨p2358, p2359, p2360, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn339 hn340 hn341 hn342]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1)
                  have hn343 : ¬ c1 (node v1 (node (node v0 v0) (node v1 p1986))) v1 := by
                    intro h
                    obtain ⟨p2361, p2362, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn344 : ¬ c2 (node v1 (node (node v0 v0) (node v1 p1986))) v1 := by
                    intro h
                    obtain ⟨p2363, p2364, p2365, p2366, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn345 : ¬ c3 (node v1 (node (node v0 v0) (node v1 p1986))) v1 := by
                    intro h
                    obtain ⟨p2367, p2368, p2369, p2370, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn346 : ¬ c4 (node v1 (node (node v0 v0) (node v1 p1986))) v1 := by
                    intro h
                    obtain ⟨p2371, p2372, p2373, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn343 hn344 hn345 hn346]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1)
                  have hn347 : ¬ c1 (node (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1 := by
                    intro h
                    obtain ⟨p2374, p2375, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn348 : ¬ c2 (node (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1 := by
                    intro h
                    obtain ⟨p2376, p2377, p2378, p2379, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn349 : ¬ c3 (node (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1 := by
                    intro h
                    obtain ⟨p2380, p2381, p2382, p2383, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy350 : c4 (node (node v1 (node (node v0 v0) (node v1 p1986))) v1) v1 := c4_intro v1 v0 (node v1 p1986)
                  rw [op_c4 hn347 hn348 hn349 hy350]
                  show v0 = v0
                  rfl
        · rw [op_free hm5 hm90 hm175 hm260]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node v2 v0)))) v1) v1)
          by_cases hm351 : c1 v1 (node v2 v0)
          · obtain ⟨p2387, p2388, ea351, eb351⟩ := c1_elim hm351
            have e351_0 : (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = v0 := by grind
            subst e351_0
            have e351_1 : (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) = v1 := by grind
            subst e351_1
            have e351_2 : v2 = p2387 := by grind
            subst e351_2
            rw [op_c1 hm351]
            show (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (op (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))))
            have hn352 : ¬ c1 (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388) := by
              intro h
              obtain ⟨p2404, p2405, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn353 : ¬ c2 (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388) := by
              intro h
              obtain ⟨p2406, p2407, p2408, p2409, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn354 : ¬ c3 (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388) := by
              intro h
              obtain ⟨p2410, p2411, p2412, p2413, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn355 : ¬ c4 (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388) := by
              intro h
              obtain ⟨p2414, p2415, p2416, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn352 hn353 hn354 hn355]
            show (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))))
            have hn356 : ¬ c1 (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388)) := by
              intro h
              obtain ⟨p2417, p2418, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn357 : ¬ c2 (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388)) := by
              intro h
              obtain ⟨p2419, p2420, p2421, p2422, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn358 : ¬ c3 (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388)) := by
              intro h
              obtain ⟨p2423, p2424, p2425, p2426, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn359 : ¬ c4 (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388)) := by
              intro h
              obtain ⟨p2427, p2428, p2429, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn356 hn357 hn358 hn359]
            show (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = (op (op (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))))
            have hn360 : ¬ c1 (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2430, p2431, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn361 : ¬ c2 (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2432, p2433, p2434, p2435, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn362 : ¬ c3 (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2436, p2437, p2438, p2439, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn363 : ¬ c4 (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2440, p2441, p2442, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn360 hn361 hn362 hn363]
            show (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = (op (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))))
            have hn364 : ¬ c1 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2443, p2444, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn365 : ¬ c2 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2445, p2446, p2447, p2448, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn366 : ¬ c3 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := by
              intro h
              obtain ⟨p2449, p2450, p2451, p2452, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy367 : c4 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))) (node (node v2 v2) p2388))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))))) (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) := c4_intro (node v2 (node v2 (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)))) (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)
            rw [op_c4 hn364 hn365 hn366 hy367]
            show (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388)) = (node (node (node (node v2 v2) p2388) (node (node v2 v2) p2388)) (node (node v2 v2) p2388))
            rfl
          · by_cases hm368 : c2 v1 (node v2 v0)
            · obtain ⟨p2456, p2457, p2458, p2459, ea368, eb368⟩ := c2_elim hm368
              have e368_0 : (node (node p2457 p2457) p2458) = v0 := by grind
              subst e368_0
              have e368_1 : (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) = v1 := by grind
              subst e368_1
              have e368_2 : (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) = v2 := by grind
              subst e368_2
              rw [op_c2 hm351 hm368]
              show (node (node p2457 p2457) p2458) = (op (op (op (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (op (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))))
              have hn369 : ¬ c1 (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457 := by
                intro h
                obtain ⟨p2479, p2480, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn370 : ¬ c2 (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457 := by
                intro h
                obtain ⟨p2481, p2482, p2483, p2484, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn371 : ¬ c3 (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457 := by
                intro h
                obtain ⟨p2485, p2486, p2487, p2488, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn372 : ¬ c4 (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457 := by
                intro h
                obtain ⟨p2489, p2490, p2491, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn369 hn370 hn371 hn372]
              show (node (node p2457 p2457) p2458) = (op (op (op (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))))
              have hn373 : ¬ c1 (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457) := by
                intro h
                obtain ⟨p2492, p2493, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn374 : ¬ c2 (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457) := by
                intro h
                obtain ⟨p2494, p2495, p2496, p2497, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn375 : ¬ c3 (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457) := by
                intro h
                obtain ⟨p2498, p2499, p2500, p2501, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn376 : ¬ c4 (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457) := by
                intro h
                obtain ⟨p2502, p2503, p2504, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn373 hn374 hn375 hn376]
              show (node (node p2457 p2457) p2458) = (op (op (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))))
              have hn377 : ¬ c1 (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2505, p2506, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn378 : ¬ c2 (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2507, p2508, p2509, p2510, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn379 : ¬ c3 (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2511, p2512, p2513, p2514, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn380 : ¬ c4 (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2515, p2516, p2517, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn377 hn378 hn379 hn380]
              show (node (node p2457 p2457) p2458) = (op (node (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))))
              have hn381 : ¬ c1 (node (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2518, p2519, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn382 : ¬ c2 (node (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2520, p2521, p2522, p2523, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn383 : ¬ c3 (node (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := by
                intro h
                obtain ⟨p2524, p2525, p2526, p2527, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy384 : c4 (node (node (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node (node (node p2457 p2457) p2458) (node (node p2457 p2457) p2458)) p2457)) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458)))) (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) := c4_intro (node p2456 (node (node (node (node p2457 p2457) p2458) (node (node p2456 p2456) p2459)) (node (node p2457 p2457) p2458))) (node (node p2457 p2457) p2458) p2457
              rw [op_c4 hn381 hn382 hn383 hy384]
              show (node (node p2457 p2457) p2458) = (node (node p2457 p2457) p2458)
              rfl
            · by_cases hm385 : c3 v1 (node v2 v0)
              · obtain ⟨p2531, p2532, p2533, p2534, ea385, eb385⟩ := c3_elim hm385
                have e385_0 : (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = v0 := by grind
                subst e385_0
                have e385_1 : (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) = v1 := by grind
                subst e385_1
                have e385_2 : v2 = p2532 := by grind
                subst e385_2
                rw [op_c3 hm351 hm368 hm385]
                show (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = (op (op (op (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (op (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))))
                have hn386 : ¬ c1 (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533 := by
                  intro h
                  obtain ⟨p2558, p2559, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn387 : ¬ c2 (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533 := by
                  intro h
                  obtain ⟨p2560, p2561, p2562, p2563, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn388 : ¬ c3 (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533 := by
                  intro h
                  obtain ⟨p2564, p2565, p2566, p2567, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn389 : ¬ c4 (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533 := by
                  intro h
                  obtain ⟨p2568, p2569, p2570, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn386 hn387 hn388 hn389]
                show (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = (op (op (op (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))))
                have hn390 : ¬ c1 (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533) := by
                  intro h
                  obtain ⟨p2571, p2572, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn391 : ¬ c2 (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533) := by
                  intro h
                  obtain ⟨p2573, p2574, p2575, p2576, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn392 : ¬ c3 (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533) := by
                  intro h
                  obtain ⟨p2577, p2578, p2579, p2580, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn393 : ¬ c4 (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533) := by
                  intro h
                  obtain ⟨p2581, p2582, p2583, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn390 hn391 hn392 hn393]
                show (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = (op (op (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))))
                have hn394 : ¬ c1 (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2584, p2585, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn395 : ¬ c2 (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2586, p2587, p2588, p2589, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn396 : ¬ c3 (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2590, p2591, p2592, p2593, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn397 : ¬ c4 (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2594, p2595, p2596, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn394 hn395 hn396 hn397]
                show (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = (op (node (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))))
                have hn398 : ¬ c1 (node (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2597, p2598, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn399 : ¬ c2 (node (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2599, p2600, p2601, p2602, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn400 : ¬ c3 (node (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := by
                  intro h
                  obtain ⟨p2603, p2604, p2605, p2606, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy401 : c4 (node (node (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))) p2533)) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))))) (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) := c4_intro (node p2531 (node v2 (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))))) (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) p2533
                rw [op_c4 hn398 hn399 hn400 hy401]
                show (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534))) = (node (node p2533 p2533) (node (node p2531 p2531) (node (node v2 v2) p2534)))
                rfl
              · by_cases hm402 : c4 v1 (node v2 v0)
                · obtain ⟨p2610, p2611, p2612, ea402, eb402⟩ := c4_elim hm402
                  have e402_0 : (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) = v1 := by grind
                  subst e402_0
                  have e402_1 : (node v2 v0) = p2610 := by grind
                  subst e402_1
                  rw [op_c4 hm351 hm368 hm385 hm402]
                  show v0 = (op (op (op (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (op (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)))
                  have hn403 : ¬ c1 (node v0 v0) p2611 := by
                    intro h
                    obtain ⟨p2639, p2640, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn404 : ¬ c2 (node v0 v0) p2611 := by
                    intro h
                    obtain ⟨p2641, p2642, p2643, p2644, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn405 : ¬ c3 (node v0 v0) p2611 := by
                    intro h
                    obtain ⟨p2645, p2646, p2647, p2648, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn406 : ¬ c4 (node v0 v0) p2611 := by
                    intro h
                    obtain ⟨p2649, p2650, p2651, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn403 hn404 hn405 hn406]
                  show v0 = (op (op (op (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)))
                  have hn407 : ¬ c1 (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611) := by
                    intro h
                    obtain ⟨p2652, p2653, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn408 : ¬ c2 (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611) := by
                    intro h
                    obtain ⟨p2654, p2655, p2656, p2657, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn409 : ¬ c3 (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611) := by
                    intro h
                    obtain ⟨p2658, p2659, p2660, p2661, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm410 : c4 (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)
                  · obtain ⟨p2662, p2663, p2664, ea410, eb410⟩ := c4_elim hm410
                    have e410_0 : (node v0 v0) = v2 := by grind
                    subst e410_0
                    have e410_1 : v0 = p2611 := by grind
                    subst e410_1
                    have e410_2 : (node (node v0 v0) v0) = p2662 := by grind
                    subst e410_2
                    have e410_3 : v0 = p2663 := by grind
                    subst e410_3
                    have e410_4 : p2612 = p2664 := by grind
                    subst e410_4
                    rw [op_c4 hn407 hn408 hn409 hm410]
                    show v0 = (op (op v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)))
                    have hn411 : ¬ c1 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := by
                      intro h
                      obtain ⟨p2691, p2692, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn412 : ¬ c2 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := by
                      intro h
                      obtain ⟨p2693, p2694, p2695, p2696, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn413 : ¬ c3 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := by
                      intro h
                      obtain ⟨p2697, p2698, p2699, p2700, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn414 : ¬ c4 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := by
                      intro h
                      obtain ⟨p2701, p2702, p2703, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn411 hn412 hn413 hn414]
                    show v0 = (op (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)))
                    have hn415 : ¬ c1 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := by
                      intro h
                      obtain ⟨p2704, p2705, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy416 : c2 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2612)) (node (node v0 v0) v0)) := c2_intro v0 v0 v0 p2612
                    rw [op_c2 hn415 hy416]
                    show v0 = v0
                    rfl
                  · rw [op_free hn407 hn408 hn409 hm410]
                    show v0 = (op (op (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)))
                    have hn417 : ¬ c1 (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2710, p2711, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn418 : ¬ c2 (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2712, p2713, p2714, p2715, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn419 : ¬ c3 (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2716, p2717, p2718, p2719, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn420 : ¬ c4 (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2720, p2721, p2722, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn417 hn418 hn419 hn420]
                    show v0 = (op (node (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)))
                    have hn421 : ¬ c1 (node (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2723, p2724, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn422 : ¬ c2 (node (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2725, p2726, p2727, p2728, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn423 : ¬ c3 (node (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := by
                      intro h
                      obtain ⟨p2729, p2730, p2731, p2732, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy424 : c4 (node (node (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) (node (node v0 v0) p2611)) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0))) (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) := c4_intro (node (node (node v2 v0) (node (node p2611 p2611) p2612)) (node v2 v0)) v0 p2611
                    rw [op_c4 hn421 hn422 hn423 hy424]
                    show v0 = v0
                    rfl
                · rw [op_free hm351 hm368 hm385 hm402]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn425 : ¬ c1 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2736, p2737, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn426 : ¬ c2 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2738, p2739, p2740, p2741, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn427 : ¬ c3 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2742, p2743, p2744, p2745, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn428 : ¬ c4 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2746, p2747, p2748, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn425 hn426 hn427 hn428]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn429 : ¬ c1 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2749, p2750, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn430 : ¬ c2 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2751, p2752, p2753, p2754, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn431 : ¬ c3 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2755, p2756, p2757, p2758, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn432 : ¬ c4 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2759, p2760, p2761, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn429 hn430 hn431 hn432]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn433 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2762, p2763, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn434 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2764, p2765, p2766, p2767, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn435 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2768, p2769, p2770, p2771, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn436 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2772, p2773, p2774, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn433 hn434 hn435 hn436]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn437 : ¬ c1 (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1 := by
                    intro h
                    obtain ⟨p2775, p2776, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn438 : ¬ c2 (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1 := by
                    intro h
                    obtain ⟨p2777, p2778, p2779, p2780, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn439 : ¬ c3 (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1 := by
                    intro h
                    obtain ⟨p2781, p2782, p2783, p2784, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy440 : c4 (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1 := c4_intro v1 v0 (node v1 (node v2 v0))
                  rw [op_c4 hn437 hn438 hn439 hy440]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A00f12acc18

#print axioms MDLab.TermModel.A00f12acc18.law
