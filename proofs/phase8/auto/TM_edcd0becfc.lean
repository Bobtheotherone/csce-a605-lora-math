/-!
# A term model for  x = ((y*((x*x)*(x*z)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aedcd0becfc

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v0 v2))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v0 v2))) v1) v1)
  by_cases hm5 : c1 v0 v2
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v0 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v2 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (op (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1)
    have hn6 : ¬ c1 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1017, p1018, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1)
    have hn10 : ¬ c1 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c3 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) := by
      intro h
      obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm13 : c4 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))
    · obtain ⟨p1040, p1041, p1042, ea13, eb13⟩ := c4_elim hm13
      have e13_0 : (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) = v1 := by grind
      subst e13_0
      have e13_1 : (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) = p1040 := by grind
      subst e13_1
      rw [op_c4 hn10 hn11 hn12 hm13]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)))) (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))))
      have hn14 : ¬ c1 p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c2 p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c3 p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1052, p1053, p1054, p1055, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c4 p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1056, p1057, p1058, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn14 hn15 hn16 hn17]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (node p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)))) (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))))
      have hn18 : ¬ c1 (node p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)))) (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1059, p1060, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy19 : c2 (node p1041 (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)))) (node (node (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014)) (node (node p1041 p1041) p1042)) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) := c2_intro p1041 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node p1013 p1013) p1014) p1042
      rw [op_c2 hn18 hy19]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
      rfl
    · rw [op_free hn10 hn11 hn12 hm13]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1)
      have hn20 : ¬ c1 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1 := by
        intro h
        obtain ⟨p1065, p1066, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c2 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1 := by
        intro h
        obtain ⟨p1067, p1068, p1069, p1070, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c3 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1 := by
        intro h
        obtain ⟨p1071, p1072, p1073, p1074, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c4 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1 := by
        intro h
        obtain ⟨p1075, p1076, p1077, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn20 hn21 hn22 hn23]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1)
      have hn24 : ¬ c1 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1 := by
        intro h
        obtain ⟨p1078, p1079, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c2 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1 := by
        intro h
        obtain ⟨p1080, p1081, p1082, p1083, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c3 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1 := by
        intro h
        obtain ⟨p1084, p1085, p1086, p1087, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy27 : c4 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1013 p1013) p1014))) v1) v1 := c4_intro v1 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node p1013 p1013) p1014)
      rw [op_c4 hn24 hn25 hn26 hy27]
      show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
      rfl
  · by_cases hm28 : c2 v0 v2
    · obtain ⟨p1091, p1092, p1093, p1094, ea28, eb28⟩ := c2_elim hm28
      have e28_0 : (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = v0 := by grind
      subst e28_0
      have e28_1 : (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)) = v2 := by grind
      subst e28_1
      rw [op_c2 hm5 hm28]
      show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (op (op v1 (op (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1)
      have hn29 : ¬ c1 (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092 := by
        intro h
        obtain ⟨p1101, p1102, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c2 (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092 := by
        intro h
        obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c3 (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092 := by
        intro h
        obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn32 : ¬ c4 (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092 := by
        intro h
        obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn29 hn30 hn31 hn32]
      show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (op (op v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1)
      have hn33 : ¬ c1 v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) := by
        intro h
        obtain ⟨p1114, p1115, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c2 v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) := by
        intro h
        obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn35 : ¬ c3 v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) := by
        intro h
        obtain ⟨p1120, p1121, p1122, p1123, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm36 : c4 v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)
      · obtain ⟨p1124, p1125, p1126, ea36, eb36⟩ := c4_elim hm36
        have e36_0 : (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) = v1 := by grind
        subst e36_0
        have e36_1 : (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) = p1124 := by grind
        subst e36_1
        rw [op_c4 hn33 hn34 hn35 hm36]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (op p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092))) (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)))
        have hn37 : ¬ c1 p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := by
          intro h
          obtain ⟨p1132, p1133, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := by
          intro h
          obtain ⟨p1134, p1135, p1136, p1137, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c4 p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := by
          intro h
          obtain ⟨p1142, p1143, p1144, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn37 hn38 hn39 hn40]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (node p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092))) (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)))
        have hn41 : ¬ c1 (node p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092))) (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := by
          intro h
          obtain ⟨p1145, p1146, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy42 : c2 (node p1125 (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092))) (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092) (node (node p1125 p1125) p1126)) (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) := c2_intro p1125 (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) p1092 p1126
        rw [op_c2 hn41 hy42]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))
        rfl
      · rw [op_free hn33 hn34 hn35 hm36]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (op (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1)
        have hn43 : ¬ c1 (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1 := by
          intro h
          obtain ⟨p1151, p1152, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn44 : ¬ c2 (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1 := by
          intro h
          obtain ⟨p1153, p1154, p1155, p1156, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c3 (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1 := by
          intro h
          obtain ⟨p1157, p1158, p1159, p1160, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c4 (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1 := by
          intro h
          obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn43 hn44 hn45 hn46]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (op (node (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1)
        have hn47 : ¬ c1 (node (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1 := by
          intro h
          obtain ⟨p1164, p1165, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 (node (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1 := by
          intro h
          obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 (node (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1 := by
          intro h
          obtain ⟨p1170, p1171, p1172, p1173, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy50 : c4 (node (node v1 (node (node (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))) p1092)) v1) v1 := c4_intro v1 (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) p1092
        rw [op_c4 hn47 hn48 hn49 hy50]
        show (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093))) = (node p1091 (node (node (node (node p1092 p1092) p1093) (node (node p1091 p1091) p1094)) (node (node p1092 p1092) p1093)))
        rfl
    · by_cases hm51 : c3 v0 v2
      · obtain ⟨p1177, p1178, p1179, p1180, ea51, eb51⟩ := c3_elim hm51
        have e51_0 : (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = v0 := by grind
        subst e51_0
        have e51_1 : (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))) = v2 := by grind
        subst e51_1
        rw [op_c3 hm5 hm28 hm51]
        show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (op (op v1 (op (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1)
        have hn52 : ¬ c1 (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179 := by
          intro h
          obtain ⟨p1191, p1192, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c2 (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179 := by
          intro h
          obtain ⟨p1193, p1194, p1195, p1196, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c3 (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179 := by
          intro h
          obtain ⟨p1197, p1198, p1199, p1200, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c4 (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179 := by
          intro h
          obtain ⟨p1201, p1202, p1203, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn52 hn53 hn54 hn55]
        show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (op (op v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1)
        have hn56 : ¬ c1 v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) := by
          intro h
          obtain ⟨p1204, p1205, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c2 v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) := by
          intro h
          obtain ⟨p1206, p1207, p1208, p1209, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c3 v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) := by
          intro h
          obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm59 : c4 v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)
        · obtain ⟨p1214, p1215, p1216, ea59, eb59⟩ := c4_elim hm59
          have e59_0 : (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) = v1 := by grind
          subst e59_0
          have e59_1 : (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) = p1214 := by grind
          subst e59_1
          rw [op_c4 hn56 hn57 hn58 hm59]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (op p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179))) (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)))
          have hn60 : ¬ c1 p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := by
            intro h
            obtain ⟨p1226, p1227, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn61 : ¬ c2 p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := by
            intro h
            obtain ⟨p1228, p1229, p1230, p1231, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c3 p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := by
            intro h
            obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c4 p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := by
            intro h
            obtain ⟨p1236, p1237, p1238, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn60 hn61 hn62 hn63]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (node p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179))) (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)))
          have hn64 : ¬ c1 (node p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179))) (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := by
            intro h
            obtain ⟨p1239, p1240, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy65 : c2 (node p1215 (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179))) (node (node (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179) (node (node p1215 p1215) p1216)) (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) := c2_intro p1215 (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) p1179 p1216
          rw [op_c2 hn64 hy65]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))
          rfl
        · rw [op_free hn56 hn57 hn58 hm59]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (op (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1)
          have hn66 : ¬ c1 (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1 := by
            intro h
            obtain ⟨p1245, p1246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c2 (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1 := by
            intro h
            obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c3 (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1 := by
            intro h
            obtain ⟨p1251, p1252, p1253, p1254, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c4 (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1 := by
            intro h
            obtain ⟨p1255, p1256, p1257, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn66 hn67 hn68 hn69]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (op (node (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1)
          have hn70 : ¬ c1 (node (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1 := by
            intro h
            obtain ⟨p1258, p1259, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c2 (node (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1 := by
            intro h
            obtain ⟨p1260, p1261, p1262, p1263, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c3 (node (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1 := by
            intro h
            obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy73 : c4 (node (node v1 (node (node (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))) p1179)) v1) v1 := c4_intro v1 (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) p1179
          rw [op_c4 hn70 hn71 hn72 hy73]
          show (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180))))) = (node p1177 (node p1178 (node (node p1179 p1179) (node (node p1177 p1177) (node (node p1178 p1178) p1180)))))
          rfl
      · by_cases hm74 : c4 v0 v2
        · obtain ⟨p1271, p1272, p1273, ea74, eb74⟩ := c4_elim hm74
          have e74_0 : (node (node v2 (node (node p1272 p1272) p1273)) v2) = v0 := by grind
          subst e74_0
          have e74_1 : v2 = p1271 := by grind
          subst e74_1
          rw [op_c4 hm5 hm28 hm51 hm74]
          show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (op (op v1 (op (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1)
          have hn75 : ¬ c1 (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272 := by
            intro h
            obtain ⟨p1287, p1288, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn76 : ¬ c2 (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272 := by
            intro h
            obtain ⟨p1289, p1290, p1291, p1292, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn77 : ¬ c3 (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272 := by
            intro h
            obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn78 : ¬ c4 (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272 := by
            intro h
            obtain ⟨p1297, p1298, p1299, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn75 hn76 hn77 hn78]
          show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (op (op v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1)
          have hn79 : ¬ c1 v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) := by
            intro h
            obtain ⟨p1300, p1301, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn80 : ¬ c2 v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) := by
            intro h
            obtain ⟨p1302, p1303, p1304, p1305, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn81 : ¬ c3 v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) := by
            intro h
            obtain ⟨p1306, p1307, p1308, p1309, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm82 : c4 v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)
          · obtain ⟨p1310, p1311, p1312, ea82, eb82⟩ := c4_elim hm82
            have e82_0 : (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) = v1 := by grind
            subst e82_0
            have e82_1 : (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) = p1310 := by grind
            subst e82_1
            rw [op_c4 hn79 hn80 hn81 hm82]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (op p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272))) (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)))
            have hn83 : ¬ c1 p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := by
              intro h
              obtain ⟨p1326, p1327, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c2 p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := by
              intro h
              obtain ⟨p1328, p1329, p1330, p1331, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c3 p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := by
              intro h
              obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn86 : ¬ c4 p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := by
              intro h
              obtain ⟨p1336, p1337, p1338, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn83 hn84 hn85 hn86]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (node p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272))) (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)))
            have hn87 : ¬ c1 (node p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272))) (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := by
              intro h
              obtain ⟨p1339, p1340, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy88 : c2 (node p1311 (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272))) (node (node (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272) (node (node p1311 p1311) p1312)) (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) := c2_intro p1311 (node (node v2 (node (node p1272 p1272) p1273)) v2) p1272 p1312
            rw [op_c2 hn87 hy88]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (node (node v2 (node (node p1272 p1272) p1273)) v2)
            rfl
          · rw [op_free hn79 hn80 hn81 hm82]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (op (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1)
            have hn89 : ¬ c1 (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1 := by
              intro h
              obtain ⟨p1345, p1346, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn90 : ¬ c2 (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1 := by
              intro h
              obtain ⟨p1347, p1348, p1349, p1350, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c3 (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1 := by
              intro h
              obtain ⟨p1351, p1352, p1353, p1354, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c4 (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1 := by
              intro h
              obtain ⟨p1355, p1356, p1357, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn89 hn90 hn91 hn92]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (op (node (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1)
            have hn93 : ¬ c1 (node (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1 := by
              intro h
              obtain ⟨p1358, p1359, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c2 (node (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1 := by
              intro h
              obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c3 (node (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1 := by
              intro h
              obtain ⟨p1364, p1365, p1366, p1367, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy96 : c4 (node (node v1 (node (node (node (node v2 (node (node p1272 p1272) p1273)) v2) (node (node v2 (node (node p1272 p1272) p1273)) v2)) p1272)) v1) v1 := c4_intro v1 (node (node v2 (node (node p1272 p1272) p1273)) v2) p1272
            rw [op_c4 hn93 hn94 hn95 hy96]
            show (node (node v2 (node (node p1272 p1272) p1273)) v2) = (node (node v2 (node (node p1272 p1272) p1273)) v2)
            rfl
        · rw [op_free hm5 hm28 hm51 hm74]
          show v0 = (op (op (op v1 (op (node v0 v0) (node v0 v2))) v1) v1)
          have hn97 : ¬ c1 (node v0 v0) (node v0 v2) := by
            intro h
            obtain ⟨p1371, p1372, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c2 (node v0 v0) (node v0 v2) := by
            intro h
            obtain ⟨p1373, p1374, p1375, p1376, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn99 : ¬ c3 (node v0 v0) (node v0 v2) := by
            intro h
            obtain ⟨p1377, p1378, p1379, p1380, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c4 (node v0 v0) (node v0 v2) := by
            intro h
            obtain ⟨p1381, p1382, p1383, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn97 hn98 hn99 hn100]
          show v0 = (op (op (op v1 (node (node v0 v0) (node v0 v2))) v1) v1)
          have hn101 : ¬ c1 v1 (node (node v0 v0) (node v0 v2)) := by
            intro h
            obtain ⟨p1384, p1385, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c2 v1 (node (node v0 v0) (node v0 v2)) := by
            intro h
            obtain ⟨p1386, p1387, p1388, p1389, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm103 : c3 v1 (node (node v0 v0) (node v0 v2))
          · obtain ⟨p1390, p1391, p1392, p1393, ea103, eb103⟩ := c3_elim hm103
            have e103_0 : (node p1392 p1392) = v0 := by grind
            subst e103_0
            have e103_1 : (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) = v1 := by grind
            subst e103_1
            have e103_2 : (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)) = v2 := by grind
            subst e103_2
            have e103_3 : (node (node p1392 p1392) (node p1392 p1392)) = p1391 := by grind
            subst e103_3
            rw [op_c3 hn101 hn102 hm103]
            show (node p1392 p1392) = (op (op p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)))))) (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))))
            have hn104 : ¬ c1 p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1411, p1412, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c2 p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c3 p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1417, p1418, p1419, p1420, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c4 p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn104 hn105 hn106 hn107]
            show (node p1392 p1392) = (op (node p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)))))) (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))))
            have hn108 : ¬ c1 (node p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)))))) (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1424, p1425, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c2 (node p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)))))) (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := by
              intro h
              obtain ⟨p1426, p1427, p1428, p1429, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy110 : c3 (node p1392 (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)))))) (node p1390 (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node (node p1390 p1390) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393))))) := c3_intro p1392 p1390 (node p1392 p1392) (node (node (node (node p1392 p1392) (node p1392 p1392)) (node (node p1392 p1392) (node p1392 p1392))) p1393)
            rw [op_c3 hn108 hn109 hy110]
            show (node p1392 p1392) = (node p1392 p1392)
            rfl
          · by_cases hm111 : c4 v1 (node (node v0 v0) (node v0 v2))
            · obtain ⟨p1434, p1435, p1436, ea111, eb111⟩ := c4_elim hm111
              have e111_0 : (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) = v1 := by grind
              subst e111_0
              have e111_1 : (node (node v0 v0) (node v0 v2)) = p1434 := by grind
              subst e111_1
              rw [op_c4 hn101 hn102 hm103 hm111]
              show v0 = (op (op p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2)))) (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))))
              have hn112 : ¬ c1 p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := by
                intro h
                obtain ⟨p1457, p1458, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c2 p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := by
                intro h
                obtain ⟨p1459, p1460, p1461, p1462, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c3 p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := by
                intro h
                obtain ⟨p1463, p1464, p1465, p1466, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c4 p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := by
                intro h
                obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn112 hn113 hn114 hn115]
              show v0 = (op (node p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2)))) (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))))
              have hn116 : ¬ c1 (node p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2)))) (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := by
                intro h
                obtain ⟨p1470, p1471, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy117 : c2 (node p1435 (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2)))) (node (node (node (node v0 v0) (node v0 v2)) (node (node p1435 p1435) p1436)) (node (node v0 v0) (node v0 v2))) := c2_intro p1435 v0 (node v0 v2) p1436
              rw [op_c2 hn116 hy117]
              show v0 = v0
              rfl
            · rw [op_free hn101 hn102 hm103 hm111]
              show v0 = (op (op (node v1 (node (node v0 v0) (node v0 v2))) v1) v1)
              have hn118 : ¬ c1 (node v1 (node (node v0 v0) (node v0 v2))) v1 := by
                intro h
                obtain ⟨p1476, p1477, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn119 : ¬ c2 (node v1 (node (node v0 v0) (node v0 v2))) v1 := by
                intro h
                obtain ⟨p1478, p1479, p1480, p1481, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn120 : ¬ c3 (node v1 (node (node v0 v0) (node v0 v2))) v1 := by
                intro h
                obtain ⟨p1482, p1483, p1484, p1485, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn121 : ¬ c4 (node v1 (node (node v0 v0) (node v0 v2))) v1 := by
                intro h
                obtain ⟨p1486, p1487, p1488, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn118 hn119 hn120 hn121]
              show v0 = (op (node (node v1 (node (node v0 v0) (node v0 v2))) v1) v1)
              have hn122 : ¬ c1 (node (node v1 (node (node v0 v0) (node v0 v2))) v1) v1 := by
                intro h
                obtain ⟨p1489, p1490, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn123 : ¬ c2 (node (node v1 (node (node v0 v0) (node v0 v2))) v1) v1 := by
                intro h
                obtain ⟨p1491, p1492, p1493, p1494, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn124 : ¬ c3 (node (node v1 (node (node v0 v0) (node v0 v2))) v1) v1 := by
                intro h
                obtain ⟨p1495, p1496, p1497, p1498, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy125 : c4 (node (node v1 (node (node v0 v0) (node v0 v2))) v1) v1 := c4_intro v1 v0 (node v0 v2)
              rw [op_c4 hn122 hn123 hn124 hy125]
              show v0 = v0
              rfl

end MDLab.TermModel.Aedcd0becfc

#print axioms MDLab.TermModel.Aedcd0becfc.law
