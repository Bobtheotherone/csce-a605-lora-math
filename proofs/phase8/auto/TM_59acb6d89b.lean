/-!
# A term model for  x = y*(x*((y*x)*(((z*w)*(y*y))*y)))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A59acb6d89b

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

/-- rule 1:  (node (node X0 (node X1 X1)) X1) * (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1))))  ->  (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) ∧ b = (node (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l a))) (node (node (l (l (r (r b)))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node X0 (node X1 X1)) X1) ∧ b = (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (l b))), (l (r (l b))), (l (l (r (r (l b))))), (l (l (r (r b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 X4 X5 : Tr) : c1 (node (node X0 (node X1 X1)) X1) (node (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node X3 (node (node X4 (node X1 X1)) X1))) (node X1 (node (node X5 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node X1 X1)) X1) * (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1))))  ->  (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) ∧ b = (node (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) (node (l (r (l a))) (node (node (l (l (r (r b)))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 X1)) X1) ∧ b = (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r (r b)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node X0 (node X1 X1)) X1) (node (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1)) (node X1 (node (node X2 (node (node (node X0 (node X1 X1)) X1) (node (node X0 (node X1 X1)) X1))) (node (node X0 (node X1 X1)) X1)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0)))  ->  (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) -/
def c3 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) (node (l (l b)) (node (node (l (l (r (r b)))) (node a a)) a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4, a = X0 ∧ b = (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0))) :=
  ⟨a, (l (l b)), (l (r (l b))), (l (l (r (r (l b))))), (l (l (r (r b)))), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 X4 : Tr) : c3 X0 (node (node X1 (node X2 (node (node X3 (node X0 X0)) X0))) (node X1 (node (node X4 (node X0 X0)) X0))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0)))  ->  X1 -/
def c4 (a b : Tr) : Prop := b = (node (l b) (node (node a (l b)) (node (node (l (l (r (r b)))) (node a a)) a)))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0))) :=
  ⟨a, (l b), (l (l (r (r b)))), rfl, h⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 X0 (node X1 (node (node X0 X1) (node (node X2 (node X0 X0)) X0))) := by
  simp [c4, l, r]

/-- rule 5:  X0 * (node X1 (node (node X0 X1) (node (node (node X2 X3) (node X0 X0)) X0)))  ->  X1 -/
def c5 (a b : Tr) : Prop := b = (node (l b) (node (node a (l b)) (node (node (node (l (l (l (r (r b))))) (r (l (l (r (r b)))))) (node a a)) a)))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node (node X0 X1) (node (node (node X2 X3) (node X0 X0)) X0))) :=
  ⟨a, (l b), (l (l (l (r (r b))))), (r (l (l (r (r b))))), rfl, h⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 X0 (node X1 (node (node X0 X1) (node (node (node X2 X3) (node X0 X0)) X0))) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) else if c2 a b then (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) else if c3 a b then (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) else if c4 a b then (l b) else if c5 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l (l (l b))) (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a)))) (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (l (r (l a))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (l (l b)) (node (l (r (l b))) (node (node (l (l (r (r (l b))))) (node a a)) a))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op v0 (op (op v1 v0) (op (op (op v2 v3) (op v1 v1)) v1)))) := by
  by_cases hm1 : c1 v1 v0
  · obtain ⟨p1000, p1001, p1002, p1003, p1004, p1005, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = v0 := by grind
    subst e1_0
    have e1_1 : (node (node p1000 (node p1001 p1001)) p1001) = v1 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (op v2 v3) (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
    by_cases hm2 : c1 v2 v3
    · obtain ⟨p1012, p1013, p1014, p1015, p1016, p1017, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node (node p1012 (node p1013 p1013)) p1013) = v2 := by grind
      subst e2_0
      have e2_1 : (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node p1013 (node (node p1017 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node (node p1012 (node p1013 p1013)) p1013)))) = v3 := by grind
      subst e2_1
      rw [op_c1 hm2]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn3 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1024, p1025, p1026, p1027, p1028, p1029, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn4 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1033, p1034, p1035, p1036, p1037, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn6 : ¬ c4 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn7 : ¬ c5 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5 hn6 hn7]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn8 : ¬ c1 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, p1049, p1050, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c2 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c3 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1054, p1055, p1056, p1057, p1058, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c4 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c5 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn8 hn9 hn10 hn11 hn12]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn13 : ¬ c1 (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1075, p1076, p1077, p1078, p1079, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
        intro h
        obtain ⟨p1083, p1084, p1085, p1086, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn18 : ¬ c1 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1087, p1088, p1089, p1090, p1091, p1092, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1096, p1097, p1098, p1099, p1100, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c4 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1101, p1102, p1103, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c5 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
        intro h
        obtain ⟨p1104, p1105, p1106, p1107, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn23 : ¬ c1 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
        intro h
        obtain ⟨p1108, p1109, p1110, p1111, p1112, p1113, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
        intro h
        obtain ⟨p1114, p1115, p1116, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c3 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
        intro h
        obtain ⟨p1117, p1118, p1119, p1120, p1121, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c4 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
        intro h
        obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c5 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
        intro h
        obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24 hn25 hn26 hn27]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
      have hn28 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, p1133, p1134, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn29 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
        intro h
        obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy30 : c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := c3_intro (node (node p1000 (node p1001 p1001)) p1001) (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) p1001 p1005 (node (node p1014 (node (node (node p1012 (node p1013 p1013)) p1013) (node (node p1012 (node p1013 p1013)) p1013))) (node p1015 (node (node p1016 (node p1013 p1013)) p1013)))
      rw [op_c3 hn28 hn29 hy30]
      show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))))
      rfl
    · by_cases hm31 : c2 v2 v3
      · obtain ⟨p1143, p1144, p1145, ea31, eb31⟩ := c2_elim hm31
        have e31_0 : (node (node p1143 (node p1144 p1144)) p1144) = v2 := by grind
        subst e31_0
        have e31_1 : (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node p1144 (node (node p1145 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144))) (node (node p1143 (node p1144 p1144)) p1144)))) = v3 := by grind
        subst e31_1
        rw [op_c2 hm2 hm31]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn32 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, p1159, p1160, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1164, p1165, p1166, p1167, p1168, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1169, p1170, p1171, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c5 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1172, p1173, p1174, p1175, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35 hn36]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn37 : ¬ c1 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1176, p1177, p1178, p1179, p1180, p1181, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1182, p1183, p1184, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1185, p1186, p1187, p1188, p1189, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c4 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1190, p1191, p1192, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c5 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1193, p1194, p1195, p1196, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn37 hn38 hn39 hn40 hn41]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn42 : ¬ c1 (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1197, p1198, p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c2 (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn44 : ¬ c3 (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1206, p1207, p1208, p1209, p1210, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c4 (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1211, p1212, p1213, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c5 (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
          intro h
          obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn42 hn43 hn44 hn45 hn46]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn47 : ¬ c1 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1218, p1219, p1220, p1221, p1222, p1223, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1224, p1225, p1226, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1227, p1228, p1229, p1230, p1231, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c4 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1232, p1233, p1234, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c5 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
          intro h
          obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49 hn50 hn51]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn52 : ¬ c1 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
          intro h
          obtain ⟨p1239, p1240, p1241, p1242, p1243, p1244, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c2 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
          intro h
          obtain ⟨p1245, p1246, p1247, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c3 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
          intro h
          obtain ⟨p1248, p1249, p1250, p1251, p1252, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c4 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
          intro h
          obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c5 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
          intro h
          obtain ⟨p1256, p1257, p1258, p1259, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn52 hn53 hn54 hn55 hn56]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
        have hn57 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
          intro h
          obtain ⟨p1260, p1261, p1262, p1263, p1264, p1265, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
          intro h
          obtain ⟨p1266, p1267, p1268, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy59 : c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144)) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := c3_intro (node (node p1000 (node p1001 p1001)) p1001) (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) p1001 p1005 (node (node (node p1143 (node p1144 p1144)) p1144) (node (node p1143 (node p1144 p1144)) p1144))
        rw [op_c3 hn57 hn58 hy59]
        show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))))
        rfl
      · by_cases hm60 : c3 v2 v3
        · obtain ⟨p1274, p1275, p1276, p1277, p1278, ea60, eb60⟩ := c3_elim hm60
          have e60_0 : (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node p1275 (node (node p1278 (node v2 v2)) v2))) = v3 := by grind
          subst e60_0
          have e60_1 : v2 = p1274 := by grind
          subst e60_1
          rw [op_c3 hm2 hm31 hm60]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn61 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1293, p1294, p1295, p1296, p1297, p1298, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1299, p1300, p1301, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1302, p1303, p1304, p1305, p1306, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c4 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn65 : ¬ c5 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63 hn64 hn65]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn66 : ¬ c1 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1314, p1315, p1316, p1317, p1318, p1319, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c2 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c3 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1323, p1324, p1325, p1326, p1327, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c4 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1328, p1329, p1330, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c5 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1331, p1332, p1333, p1334, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn66 hn67 hn68 hn69 hn70]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn71 : ¬ c1 (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1335, p1336, p1337, p1338, p1339, p1340, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c2 (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1341, p1342, p1343, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn73 : ¬ c3 (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1344, p1345, p1346, p1347, p1348, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c4 (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c5 (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
            intro h
            obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn71 hn72 hn73 hn74 hn75]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn76 : ¬ c1 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1356, p1357, p1358, p1359, p1360, p1361, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn77 : ¬ c2 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1362, p1363, p1364, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn78 : ¬ c3 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1365, p1366, p1367, p1368, p1369, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn79 : ¬ c4 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn80 : ¬ c5 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
            intro h
            obtain ⟨p1373, p1374, p1375, p1376, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn76 hn77 hn78 hn79 hn80]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn81 : ¬ c1 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
            intro h
            obtain ⟨p1377, p1378, p1379, p1380, p1381, p1382, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn82 : ¬ c2 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
            intro h
            obtain ⟨p1383, p1384, p1385, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn83 : ¬ c3 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
            intro h
            obtain ⟨p1386, p1387, p1388, p1389, p1390, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn84 : ¬ c4 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
            intro h
            obtain ⟨p1391, p1392, p1393, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c5 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
            intro h
            obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn81 hn82 hn83 hn84 hn85]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
          have hn86 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
            intro h
            obtain ⟨p1398, p1399, p1400, p1401, p1402, p1403, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn87 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
            intro h
            obtain ⟨p1404, p1405, p1406, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy88 : c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2))) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := c3_intro (node (node p1000 (node p1001 p1001)) p1001) (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) p1001 p1005 (node p1275 (node p1276 (node (node p1277 (node v2 v2)) v2)))
          rw [op_c3 hn86 hn87 hy88]
          show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))))
          rfl
        · by_cases hm89 : c4 v2 v3
          · obtain ⟨p1412, p1413, p1414, ea89, eb89⟩ := c4_elim hm89
            have e89_0 : (node p1413 (node (node v2 p1413) (node (node p1414 (node v2 v2)) v2))) = v3 := by grind
            subst e89_0
            have e89_1 : v2 = p1412 := by grind
            subst e89_1
            rw [op_c4 hm2 hm31 hm60 hm89]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op p1413 (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn90 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1432, p1433, p1434, p1435, p1436, p1437, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn91 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1438, p1439, p1440, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1441, p1442, p1443, p1444, p1445, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn93 : ¬ c4 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1446, p1447, p1448, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c5 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1449, p1450, p1451, p1452, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn90 hn91 hn92 hn93 hn94]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn95 : ¬ c1 p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1453, p1454, p1455, p1456, p1457, p1458, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c2 p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1459, p1460, p1461, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c3 p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1462, p1463, p1464, p1465, p1466, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn98 : ¬ c4 p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c5 p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1470, p1471, p1472, p1473, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn95 hn96 hn97 hn98 hn99]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn100 : ¬ c1 (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1474, p1475, p1476, p1477, p1478, p1479, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c2 (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1480, p1481, p1482, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c3 (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1483, p1484, p1485, p1486, p1487, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c4 (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1488, p1489, p1490, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c5 (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1491, p1492, p1493, p1494, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn100 hn101 hn102 hn103 hn104]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn105 : ¬ c1 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1495, p1496, p1497, p1498, p1499, p1500, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c2 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c3 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1504, p1505, p1506, p1507, p1508, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c4 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1509, p1510, p1511, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c5 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1512, p1513, p1514, p1515, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn105 hn106 hn107 hn108 hn109]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn110 : ¬ c1 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1516, p1517, p1518, p1519, p1520, p1521, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c2 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1522, p1523, p1524, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c3 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1525, p1526, p1527, p1528, p1529, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c4 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1530, p1531, p1532, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c5 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1533, p1534, p1535, p1536, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn110 hn111 hn112 hn113 hn114]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn115 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
              intro h
              obtain ⟨p1537, p1538, p1539, p1540, p1541, p1542, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn116 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
              intro h
              obtain ⟨p1543, p1544, p1545, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy117 : c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node p1413 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := c3_intro (node (node p1000 (node p1001 p1001)) p1001) (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) p1001 p1005 p1413
            rw [op_c3 hn115 hn116 hy117]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))))
            rfl
          · have hn118 : ¬ c5 v2 v3 := by
              intro h
              obtain ⟨p1551, p1552, p1553, p1554, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro v2 p1552 (node p1553 p1554)
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm2 hm31 hm60 hm89 hn118]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node v2 v3) (op (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn119 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1572, p1573, p1574, p1575, p1576, p1577, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn120 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1578, p1579, p1580, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1581, p1582, p1583, p1584, p1585, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c4 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1586, p1587, p1588, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn123 : ¬ c5 (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1589, p1590, p1591, p1592, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn119 hn120 hn121 hn122 hn123]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (op (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn124 : ¬ c1 (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1593, p1594, p1595, p1596, p1597, p1598, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c2 (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1599, p1600, p1601, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c3 (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1602, p1603, p1604, p1605, p1606, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn127 : ¬ c4 (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1607, p1608, p1609, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn128 : ¬ c5 (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn124 hn125 hn126 hn127 hn128]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (op (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn129 : ¬ c1 (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1614, p1615, p1616, p1617, p1618, p1619, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c2 (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1620, p1621, p1622, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn131 : ¬ c3 (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1623, p1624, p1625, p1626, p1627, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn132 : ¬ c4 (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1628, p1629, p1630, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn133 : ¬ c5 (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001) := by
              intro h
              obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn129 hn130 hn131 hn132 hn133]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (op (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn134 : ¬ c1 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1635, p1636, p1637, p1638, p1639, p1640, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c2 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c3 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1644, p1645, p1646, p1647, p1648, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c4 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1649, p1650, p1651, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c5 (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)) := by
              intro h
              obtain ⟨p1652, p1653, p1654, p1655, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn134 hn135 hn136 hn137 hn138]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (op (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn139 : ¬ c1 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1656, p1657, p1658, p1659, p1660, p1661, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c2 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1662, p1663, p1664, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c3 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1665, p1666, p1667, p1668, p1669, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c4 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c5 (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))) := by
              intro h
              obtain ⟨p1673, p1674, p1675, p1676, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn139 hn140 hn141 hn142 hn143]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (op (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))))
            have hn144 : ¬ c1 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
              intro h
              obtain ⟨p1677, p1678, p1679, p1680, p1681, p1682, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c2 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := by
              intro h
              obtain ⟨p1683, p1684, p1685, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy146 : c3 (node (node p1000 (node p1001 p1001)) p1001) (node (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node (node (node v2 v3) (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) := c3_intro (node (node p1000 (node p1001 p1001)) p1001) (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) p1001 p1005 (node v2 v3)
            rw [op_c3 hn144 hn145 hy146]
            show (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001)))) = (node (node (node p1002 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node p1003 (node (node p1004 (node p1001 p1001)) p1001))) (node p1001 (node (node p1005 (node (node (node p1000 (node p1001 p1001)) p1001) (node (node p1000 (node p1001 p1001)) p1001))) (node (node p1000 (node p1001 p1001)) p1001))))
            rfl
  · by_cases hm147 : c2 v1 v0
    · obtain ⟨p1691, p1692, p1693, ea147, eb147⟩ := c2_elim hm147
      have e147_0 : (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = v0 := by grind
      subst e147_0
      have e147_1 : (node (node p1691 (node p1692 p1692)) p1692) = v1 := by grind
      subst e147_1
      rw [op_c2 hm1 hm147]
      show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (op v2 v3) (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
      by_cases hm148 : c1 v2 v3
      · obtain ⟨p1703, p1704, p1705, p1706, p1707, p1708, ea148, eb148⟩ := c1_elim hm148
        have e148_0 : (node (node p1703 (node p1704 p1704)) p1704) = v2 := by grind
        subst e148_0
        have e148_1 : (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node p1704 (node (node p1708 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node (node p1703 (node p1704 p1704)) p1704)))) = v3 := by grind
        subst e148_1
        rw [op_c1 hm148]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn149 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1721, p1722, p1723, p1724, p1725, p1726, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn150 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1727, p1728, p1729, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn151 : ¬ c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1730, p1731, p1732, p1733, p1734, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn152 : ¬ c4 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1735, p1736, p1737, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn153 : ¬ c5 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1738, p1739, p1740, p1741, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn149 hn150 hn151 hn152 hn153]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn154 : ¬ c1 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1742, p1743, p1744, p1745, p1746, p1747, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn155 : ¬ c2 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1748, p1749, p1750, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn156 : ¬ c3 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1751, p1752, p1753, p1754, p1755, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn157 : ¬ c4 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1756, p1757, p1758, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn158 : ¬ c5 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1759, p1760, p1761, p1762, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn154 hn155 hn156 hn157 hn158]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn159 : ¬ c1 (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1763, p1764, p1765, p1766, p1767, p1768, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn160 : ¬ c2 (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1769, p1770, p1771, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn161 : ¬ c3 (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1772, p1773, p1774, p1775, p1776, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn162 : ¬ c4 (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1777, p1778, p1779, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn163 : ¬ c5 (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
          intro h
          obtain ⟨p1780, p1781, p1782, p1783, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn159 hn160 hn161 hn162 hn163]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn164 : ¬ c1 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1784, p1785, p1786, p1787, p1788, p1789, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn165 : ¬ c2 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1790, p1791, p1792, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn166 : ¬ c3 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1793, p1794, p1795, p1796, p1797, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn167 : ¬ c4 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1798, p1799, p1800, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn168 : ¬ c5 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
          intro h
          obtain ⟨p1801, p1802, p1803, p1804, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn164 hn165 hn166 hn167 hn168]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn169 : ¬ c1 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
          intro h
          obtain ⟨p1805, p1806, p1807, p1808, p1809, p1810, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn170 : ¬ c2 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
          intro h
          obtain ⟨p1811, p1812, p1813, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn171 : ¬ c3 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
          intro h
          obtain ⟨p1814, p1815, p1816, p1817, p1818, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn172 : ¬ c4 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
          intro h
          obtain ⟨p1819, p1820, p1821, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn173 : ¬ c5 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
          intro h
          obtain ⟨p1822, p1823, p1824, p1825, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn169 hn170 hn171 hn172 hn173]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
        have hn174 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
          intro h
          obtain ⟨p1826, p1827, p1828, p1829, p1830, p1831, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn175 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
          intro h
          obtain ⟨p1832, p1833, p1834, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy176 : c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := c3_intro (node (node p1691 (node p1692 p1692)) p1692) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) p1692 p1693 (node (node p1705 (node (node (node p1703 (node p1704 p1704)) p1704) (node (node p1703 (node p1704 p1704)) p1704))) (node p1706 (node (node p1707 (node p1704 p1704)) p1704)))
        rw [op_c3 hn174 hn175 hy176]
        show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))))
        rfl
      · by_cases hm177 : c2 v2 v3
        · obtain ⟨p1840, p1841, p1842, ea177, eb177⟩ := c2_elim hm177
          have e177_0 : (node (node p1840 (node p1841 p1841)) p1841) = v2 := by grind
          subst e177_0
          have e177_1 : (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node p1841 (node (node p1842 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841))) (node (node p1840 (node p1841 p1841)) p1841)))) = v3 := by grind
          subst e177_1
          rw [op_c2 hm148 hm177]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn178 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1858, p1859, p1860, p1861, p1862, p1863, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1864, p1865, p1866, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1867, p1868, p1869, p1870, p1871, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn181 : ¬ c4 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1872, p1873, p1874, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c5 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1875, p1876, p1877, p1878, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn178 hn179 hn180 hn181 hn182]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn183 : ¬ c1 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1879, p1880, p1881, p1882, p1883, p1884, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn184 : ¬ c2 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1885, p1886, p1887, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn185 : ¬ c3 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1888, p1889, p1890, p1891, p1892, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn186 : ¬ c4 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1893, p1894, p1895, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn187 : ¬ c5 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1896, p1897, p1898, p1899, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn183 hn184 hn185 hn186 hn187]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn188 : ¬ c1 (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1900, p1901, p1902, p1903, p1904, p1905, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn189 : ¬ c2 (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1906, p1907, p1908, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn190 : ¬ c3 (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1909, p1910, p1911, p1912, p1913, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c4 (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1914, p1915, p1916, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn192 : ¬ c5 (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
            intro h
            obtain ⟨p1917, p1918, p1919, p1920, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn188 hn189 hn190 hn191 hn192]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn193 : ¬ c1 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1921, p1922, p1923, p1924, p1925, p1926, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn194 : ¬ c2 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1927, p1928, p1929, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn195 : ¬ c3 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1930, p1931, p1932, p1933, p1934, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn196 : ¬ c4 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1935, p1936, p1937, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn197 : ¬ c5 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
            intro h
            obtain ⟨p1938, p1939, p1940, p1941, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn193 hn194 hn195 hn196 hn197]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn198 : ¬ c1 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
            intro h
            obtain ⟨p1942, p1943, p1944, p1945, p1946, p1947, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn199 : ¬ c2 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
            intro h
            obtain ⟨p1948, p1949, p1950, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn200 : ¬ c3 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
            intro h
            obtain ⟨p1951, p1952, p1953, p1954, p1955, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn201 : ¬ c4 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
            intro h
            obtain ⟨p1956, p1957, p1958, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn202 : ¬ c5 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
            intro h
            obtain ⟨p1959, p1960, p1961, p1962, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn198 hn199 hn200 hn201 hn202]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
          have hn203 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
            intro h
            obtain ⟨p1963, p1964, p1965, p1966, p1967, p1968, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn204 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
            intro h
            obtain ⟨p1969, p1970, p1971, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy205 : c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841)) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := c3_intro (node (node p1691 (node p1692 p1692)) p1692) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) p1692 p1693 (node (node (node p1840 (node p1841 p1841)) p1841) (node (node p1840 (node p1841 p1841)) p1841))
          rw [op_c3 hn203 hn204 hy205]
          show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))))
          rfl
        · by_cases hm206 : c3 v2 v3
          · obtain ⟨p1977, p1978, p1979, p1980, p1981, ea206, eb206⟩ := c3_elim hm206
            have e206_0 : (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node p1978 (node (node p1981 (node v2 v2)) v2))) = v3 := by grind
            subst e206_0
            have e206_1 : v2 = p1977 := by grind
            subst e206_1
            rw [op_c3 hm148 hm177 hm206]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn207 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2002, p2003, p2004, p2005, p2006, p2007, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn208 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2008, p2009, p2010, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn209 : ¬ c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2011, p2012, p2013, p2014, p2015, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn210 : ¬ c4 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2016, p2017, p2018, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn211 : ¬ c5 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2019, p2020, p2021, p2022, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn207 hn208 hn209 hn210 hn211]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn212 : ¬ c1 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2023, p2024, p2025, p2026, p2027, p2028, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn213 : ¬ c2 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2029, p2030, p2031, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn214 : ¬ c3 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2032, p2033, p2034, p2035, p2036, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn215 : ¬ c4 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2037, p2038, p2039, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn216 : ¬ c5 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2040, p2041, p2042, p2043, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn212 hn213 hn214 hn215 hn216]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn217 : ¬ c1 (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2044, p2045, p2046, p2047, p2048, p2049, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn218 : ¬ c2 (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2050, p2051, p2052, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn219 : ¬ c3 (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2053, p2054, p2055, p2056, p2057, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c4 (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2058, p2059, p2060, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn221 : ¬ c5 (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
              intro h
              obtain ⟨p2061, p2062, p2063, p2064, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn217 hn218 hn219 hn220 hn221]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn222 : ¬ c1 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2065, p2066, p2067, p2068, p2069, p2070, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn223 : ¬ c2 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2071, p2072, p2073, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c3 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2074, p2075, p2076, p2077, p2078, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c4 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2079, p2080, p2081, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c5 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
              intro h
              obtain ⟨p2082, p2083, p2084, p2085, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn222 hn223 hn224 hn225 hn226]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn227 : ¬ c1 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
              intro h
              obtain ⟨p2086, p2087, p2088, p2089, p2090, p2091, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn228 : ¬ c2 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
              intro h
              obtain ⟨p2092, p2093, p2094, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c3 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
              intro h
              obtain ⟨p2095, p2096, p2097, p2098, p2099, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn230 : ¬ c4 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
              intro h
              obtain ⟨p2100, p2101, p2102, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn231 : ¬ c5 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
              intro h
              obtain ⟨p2103, p2104, p2105, p2106, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn227 hn228 hn229 hn230 hn231]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
            have hn232 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
              intro h
              obtain ⟨p2107, p2108, p2109, p2110, p2111, p2112, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn233 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
              intro h
              obtain ⟨p2113, p2114, p2115, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy234 : c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2))) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := c3_intro (node (node p1691 (node p1692 p1692)) p1692) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) p1692 p1693 (node p1978 (node p1979 (node (node p1980 (node v2 v2)) v2)))
            rw [op_c3 hn232 hn233 hy234]
            show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))))
            rfl
          · by_cases hm235 : c4 v2 v3
            · obtain ⟨p2121, p2122, p2123, ea235, eb235⟩ := c4_elim hm235
              have e235_0 : (node p2122 (node (node v2 p2122) (node (node p2123 (node v2 v2)) v2))) = v3 := by grind
              subst e235_0
              have e235_1 : v2 = p2121 := by grind
              subst e235_1
              rw [op_c4 hm148 hm177 hm206 hm235]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op p2122 (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn236 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2147, p2148, p2149, p2150, p2151, p2152, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn237 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2153, p2154, p2155, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn238 : ¬ c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2156, p2157, p2158, p2159, p2160, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn239 : ¬ c4 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2161, p2162, p2163, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn240 : ¬ c5 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2164, p2165, p2166, p2167, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn236 hn237 hn238 hn239 hn240]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn241 : ¬ c1 p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2168, p2169, p2170, p2171, p2172, p2173, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn242 : ¬ c2 p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2174, p2175, p2176, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn243 : ¬ c3 p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2177, p2178, p2179, p2180, p2181, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn244 : ¬ c4 p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2182, p2183, p2184, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn245 : ¬ c5 p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2185, p2186, p2187, p2188, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn241 hn242 hn243 hn244 hn245]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn246 : ¬ c1 (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2189, p2190, p2191, p2192, p2193, p2194, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn247 : ¬ c2 (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2195, p2196, p2197, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn248 : ¬ c3 (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2198, p2199, p2200, p2201, p2202, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn249 : ¬ c4 (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2203, p2204, p2205, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn250 : ¬ c5 (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2206, p2207, p2208, p2209, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn246 hn247 hn248 hn249 hn250]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn251 : ¬ c1 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2210, p2211, p2212, p2213, p2214, p2215, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn252 : ¬ c2 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2216, p2217, p2218, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn253 : ¬ c3 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2219, p2220, p2221, p2222, p2223, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn254 : ¬ c4 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2224, p2225, p2226, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn255 : ¬ c5 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2227, p2228, p2229, p2230, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn251 hn252 hn253 hn254 hn255]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn256 : ¬ c1 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2231, p2232, p2233, p2234, p2235, p2236, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn257 : ¬ c2 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2237, p2238, p2239, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn258 : ¬ c3 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2240, p2241, p2242, p2243, p2244, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn259 : ¬ c4 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2245, p2246, p2247, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c5 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2248, p2249, p2250, p2251, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn256 hn257 hn258 hn259 hn260]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn261 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
                intro h
                obtain ⟨p2252, p2253, p2254, p2255, p2256, p2257, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn262 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
                intro h
                obtain ⟨p2258, p2259, p2260, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy263 : c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node p2122 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := c3_intro (node (node p1691 (node p1692 p1692)) p1692) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) p1692 p1693 p2122
              rw [op_c3 hn261 hn262 hy263]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))))
              rfl
            · have hn264 : ¬ c5 v2 v3 := by
                intro h
                obtain ⟨p2266, p2267, p2268, p2269, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro v2 p2267 (node p2268 p2269)
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm148 hm177 hm206 hm235 hn264]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node v2 v3) (op (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn265 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2293, p2294, p2295, p2296, p2297, p2298, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2299, p2300, p2301, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn267 : ¬ c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2302, p2303, p2304, p2305, p2306, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn268 : ¬ c4 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2307, p2308, p2309, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c5 (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2310, p2311, p2312, p2313, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn265 hn266 hn267 hn268 hn269]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (op (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn270 : ¬ c1 (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2314, p2315, p2316, p2317, p2318, p2319, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn271 : ¬ c2 (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2320, p2321, p2322, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn272 : ¬ c3 (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2323, p2324, p2325, p2326, p2327, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn273 : ¬ c4 (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2328, p2329, p2330, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn274 : ¬ c5 (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2331, p2332, p2333, p2334, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn270 hn271 hn272 hn273 hn274]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (op (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn275 : ¬ c1 (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2335, p2336, p2337, p2338, p2339, p2340, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn276 : ¬ c2 (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2341, p2342, p2343, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn277 : ¬ c3 (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2344, p2345, p2346, p2347, p2348, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn278 : ¬ c4 (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2349, p2350, p2351, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn279 : ¬ c5 (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692) := by
                intro h
                obtain ⟨p2352, p2353, p2354, p2355, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn275 hn276 hn277 hn278 hn279]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (op (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn280 : ¬ c1 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2356, p2357, p2358, p2359, p2360, p2361, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c2 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2362, p2363, p2364, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c3 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2365, p2366, p2367, p2368, p2369, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn283 : ¬ c4 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2370, p2371, p2372, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c5 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)) := by
                intro h
                obtain ⟨p2373, p2374, p2375, p2376, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn280 hn281 hn282 hn283 hn284]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (op (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn285 : ¬ c1 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2377, p2378, p2379, p2380, p2381, p2382, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn286 : ¬ c2 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2383, p2384, p2385, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn287 : ¬ c3 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2386, p2387, p2388, p2389, p2390, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn288 : ¬ c4 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2391, p2392, p2393, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn289 : ¬ c5 (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))) := by
                intro h
                obtain ⟨p2394, p2395, p2396, p2397, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn285 hn286 hn287 hn288 hn289]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (op (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))))
              have hn290 : ¬ c1 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
                intro h
                obtain ⟨p2398, p2399, p2400, p2401, p2402, p2403, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn291 : ¬ c2 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := by
                intro h
                obtain ⟨p2404, p2405, p2406, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy292 : c3 (node (node p1691 (node p1692 p1692)) p1692) (node (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node (node (node v2 v3) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) := c3_intro (node (node p1691 (node p1692 p1692)) p1692) (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) p1692 p1693 (node v2 v3)
              rw [op_c3 hn290 hn291 hy292]
              show (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692)))) = (node (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692)) (node p1692 (node (node p1693 (node (node (node p1691 (node p1692 p1692)) p1692) (node (node p1691 (node p1692 p1692)) p1692))) (node (node p1691 (node p1692 p1692)) p1692))))
              rfl
    · by_cases hm293 : c3 v1 v0
      · obtain ⟨p2412, p2413, p2414, p2415, p2416, ea293, eb293⟩ := c3_elim hm293
        have e293_0 : (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = v0 := by grind
        subst e293_0
        have e293_1 : v1 = p2412 := by grind
        subst e293_1
        rw [op_c3 hm1 hm147 hm293]
        show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (op v2 v3) (op v1 v1)) v1))))
        by_cases hm294 : c1 v2 v3
        · obtain ⟨p2431, p2432, p2433, p2434, p2435, p2436, ea294, eb294⟩ := c1_elim hm294
          have e294_0 : (node (node p2431 (node p2432 p2432)) p2432) = v2 := by grind
          subst e294_0
          have e294_1 : (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node p2432 (node (node p2436 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node (node p2431 (node p2432 p2432)) p2432)))) = v3 := by grind
          subst e294_1
          rw [op_c1 hm294]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (op v1 v1)) v1))))
          have hn295 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2452, p2453, p2454, p2455, p2456, p2457, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn296 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2458, p2459, p2460, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn297 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2461, p2462, p2463, p2464, p2465, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn298 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2466, p2467, p2468, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn299 : ¬ c5 v1 v1 := by
            intro h
            obtain ⟨p2469, p2470, p2471, p2472, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn295 hn296 hn297 hn298 hn299]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))))
          have hn300 : ¬ c1 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1) := by
            intro h
            obtain ⟨p2473, p2474, p2475, p2476, p2477, p2478, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn301 : ¬ c2 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1) := by
            intro h
            obtain ⟨p2479, p2480, p2481, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn302 : ¬ c3 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1) := by
            intro h
            obtain ⟨p2482, p2483, p2484, p2485, p2486, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn303 : ¬ c4 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1) := by
            intro h
            obtain ⟨p2487, p2488, p2489, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn304 : ¬ c5 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1) := by
            intro h
            obtain ⟨p2490, p2491, p2492, p2493, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn300 hn301 hn302 hn303 hn304]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))))
          have hn305 : ¬ c1 (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2494, p2495, p2496, p2497, p2498, p2499, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn306 : ¬ c2 (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2500, p2501, p2502, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn307 : ¬ c3 (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2503, p2504, p2505, p2506, p2507, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn308 : ¬ c4 (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2508, p2509, p2510, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn309 : ¬ c5 (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1 := by
            intro h
            obtain ⟨p2511, p2512, p2513, p2514, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn305 hn306 hn307 hn308 hn309]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))))
          have hn310 : ¬ c1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2515, p2516, p2517, p2518, p2519, p2520, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn311 : ¬ c2 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2521, p2522, p2523, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn312 : ¬ c3 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2524, p2525, p2526, p2527, p2528, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn313 : ¬ c4 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2529, p2530, p2531, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn314 : ¬ c5 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1) := by
            intro h
            obtain ⟨p2532, p2533, p2534, p2535, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn310 hn311 hn312 hn313 hn314]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))))
          have hn315 : ¬ c1 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2536, p2537, p2538, p2539, p2540, p2541, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn316 : ¬ c2 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2542, p2543, p2544, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn317 : ¬ c3 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2545, p2546, p2547, p2548, p2549, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn318 : ¬ c4 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2550, p2551, p2552, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn319 : ¬ c5 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1)) := by
            intro h
            obtain ⟨p2553, p2554, p2555, p2556, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn315 hn316 hn317 hn318 hn319]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))))
          have hn320 : ¬ c1 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))) := by
            intro h
            obtain ⟨p2557, p2558, p2559, p2560, p2561, p2562, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn321 : ¬ c2 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))) := by
            intro h
            obtain ⟨p2563, p2564, p2565, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy322 : c3 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432))) (node v1 v1)) v1))) := c3_intro v1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) p2413 p2416 (node (node p2433 (node (node (node p2431 (node p2432 p2432)) p2432) (node (node p2431 (node p2432 p2432)) p2432))) (node p2434 (node (node p2435 (node p2432 p2432)) p2432)))
          rw [op_c3 hn320 hn321 hy322]
          show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1)))
          rfl
        · by_cases hm323 : c2 v2 v3
          · obtain ⟨p2571, p2572, p2573, ea323, eb323⟩ := c2_elim hm323
            have e323_0 : (node (node p2571 (node p2572 p2572)) p2572) = v2 := by grind
            subst e323_0
            have e323_1 : (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node p2572 (node (node p2573 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572))) (node (node p2571 (node p2572 p2572)) p2572)))) = v3 := by grind
            subst e323_1
            rw [op_c2 hm294 hm323]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (op v1 v1)) v1))))
            have hn324 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2592, p2593, p2594, p2595, p2596, p2597, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn325 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2598, p2599, p2600, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn326 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2601, p2602, p2603, p2604, p2605, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn327 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2606, p2607, p2608, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn328 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p2609, p2610, p2611, p2612, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn324 hn325 hn326 hn327 hn328]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))))
            have hn329 : ¬ c1 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1) := by
              intro h
              obtain ⟨p2613, p2614, p2615, p2616, p2617, p2618, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn330 : ¬ c2 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1) := by
              intro h
              obtain ⟨p2619, p2620, p2621, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn331 : ¬ c3 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1) := by
              intro h
              obtain ⟨p2622, p2623, p2624, p2625, p2626, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn332 : ¬ c4 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1) := by
              intro h
              obtain ⟨p2627, p2628, p2629, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn333 : ¬ c5 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1) := by
              intro h
              obtain ⟨p2630, p2631, p2632, p2633, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn329 hn330 hn331 hn332 hn333]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))))
            have hn334 : ¬ c1 (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2634, p2635, p2636, p2637, p2638, p2639, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn335 : ¬ c2 (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2640, p2641, p2642, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn336 : ¬ c3 (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2643, p2644, p2645, p2646, p2647, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn337 : ¬ c4 (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2648, p2649, p2650, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn338 : ¬ c5 (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p2651, p2652, p2653, p2654, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn334 hn335 hn336 hn337 hn338]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))))
            have hn339 : ¬ c1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2655, p2656, p2657, p2658, p2659, p2660, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn340 : ¬ c2 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2661, p2662, p2663, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn341 : ¬ c3 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2664, p2665, p2666, p2667, p2668, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn342 : ¬ c4 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2669, p2670, p2671, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn343 : ¬ c5 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p2672, p2673, p2674, p2675, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn339 hn340 hn341 hn342 hn343]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))))
            have hn344 : ¬ c1 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2676, p2677, p2678, p2679, p2680, p2681, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn345 : ¬ c2 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2682, p2683, p2684, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn346 : ¬ c3 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2685, p2686, p2687, p2688, p2689, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn347 : ¬ c4 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2690, p2691, p2692, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn348 : ¬ c5 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p2693, p2694, p2695, p2696, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn344 hn345 hn346 hn347 hn348]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))))
            have hn349 : ¬ c1 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p2697, p2698, p2699, p2700, p2701, p2702, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn350 : ¬ c2 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p2703, p2704, p2705, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy351 : c3 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572)) (node v1 v1)) v1))) := c3_intro v1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) p2413 p2416 (node (node (node p2571 (node p2572 p2572)) p2572) (node (node p2571 (node p2572 p2572)) p2572))
            rw [op_c3 hn349 hn350 hy351]
            show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1)))
            rfl
          · by_cases hm352 : c3 v2 v3
            · obtain ⟨p2711, p2712, p2713, p2714, p2715, ea352, eb352⟩ := c3_elim hm352
              have e352_0 : (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node p2712 (node (node p2715 (node v2 v2)) v2))) = v3 := by grind
              subst e352_0
              have e352_1 : v2 = p2711 := by grind
              subst e352_1
              rw [op_c3 hm294 hm323 hm352]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (op v1 v1)) v1))))
              have hn353 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2739, p2740, p2741, p2742, p2743, p2744, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn354 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2745, p2746, p2747, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn355 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2748, p2749, p2750, p2751, p2752, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn356 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2753, p2754, p2755, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn357 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p2756, p2757, p2758, p2759, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn353 hn354 hn355 hn356 hn357]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn358 : ¬ c1 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p2760, p2761, p2762, p2763, p2764, p2765, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn359 : ¬ c2 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p2766, p2767, p2768, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn360 : ¬ c3 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p2769, p2770, p2771, p2772, p2773, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn361 : ¬ c4 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p2774, p2775, p2776, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn362 : ¬ c5 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1) := by
                intro h
                obtain ⟨p2777, p2778, p2779, p2780, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn358 hn359 hn360 hn361 hn362]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn363 : ¬ c1 (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2781, p2782, p2783, p2784, p2785, p2786, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn364 : ¬ c2 (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2787, p2788, p2789, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn365 : ¬ c3 (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2790, p2791, p2792, p2793, p2794, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn366 : ¬ c4 (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2795, p2796, p2797, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn367 : ¬ c5 (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p2798, p2799, p2800, p2801, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn363 hn364 hn365 hn366 hn367]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn368 : ¬ c1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2802, p2803, p2804, p2805, p2806, p2807, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn369 : ¬ c2 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2808, p2809, p2810, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn370 : ¬ c3 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2811, p2812, p2813, p2814, p2815, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn371 : ¬ c4 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2816, p2817, p2818, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn372 : ¬ c5 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p2819, p2820, p2821, p2822, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn368 hn369 hn370 hn371 hn372]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn373 : ¬ c1 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2823, p2824, p2825, p2826, p2827, p2828, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn374 : ¬ c2 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2829, p2830, p2831, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn375 : ¬ c3 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2832, p2833, p2834, p2835, p2836, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn376 : ¬ c4 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2837, p2838, p2839, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn377 : ¬ c5 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p2840, p2841, p2842, p2843, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn373 hn374 hn375 hn376 hn377]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))))
              have hn378 : ¬ c1 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p2844, p2845, p2846, p2847, p2848, p2849, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn379 : ¬ c2 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p2850, p2851, p2852, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy380 : c3 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2))) (node v1 v1)) v1))) := c3_intro v1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) p2413 p2416 (node p2712 (node p2713 (node (node p2714 (node v2 v2)) v2)))
              rw [op_c3 hn378 hn379 hy380]
              show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1)))
              rfl
            · by_cases hm381 : c4 v2 v3
              · obtain ⟨p2858, p2859, p2860, ea381, eb381⟩ := c4_elim hm381
                have e381_0 : (node p2859 (node (node v2 p2859) (node (node p2860 (node v2 v2)) v2))) = v3 := by grind
                subst e381_0
                have e381_1 : v2 = p2858 := by grind
                subst e381_1
                rw [op_c4 hm294 hm323 hm352 hm381]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op p2859 (op v1 v1)) v1))))
                have hn382 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p2887, p2888, p2889, p2890, p2891, p2892, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn383 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p2893, p2894, p2895, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn384 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p2896, p2897, p2898, p2899, p2900, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn385 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p2901, p2902, p2903, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn386 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p2904, p2905, p2906, p2907, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn382 hn383 hn384 hn385 hn386]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op p2859 (node v1 v1)) v1))))
                have hn387 : ¬ c1 p2859 (node v1 v1) := by
                  intro h
                  obtain ⟨p2908, p2909, p2910, p2911, p2912, p2913, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn388 : ¬ c2 p2859 (node v1 v1) := by
                  intro h
                  obtain ⟨p2914, p2915, p2916, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn389 : ¬ c3 p2859 (node v1 v1) := by
                  intro h
                  obtain ⟨p2917, p2918, p2919, p2920, p2921, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn390 : ¬ c4 p2859 (node v1 v1) := by
                  intro h
                  obtain ⟨p2922, p2923, p2924, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn391 : ¬ c5 p2859 (node v1 v1) := by
                  intro h
                  obtain ⟨p2925, p2926, p2927, p2928, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn387 hn388 hn389 hn390 hn391]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (node p2859 (node v1 v1)) v1))))
                have hn392 : ¬ c1 (node p2859 (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p2929, p2930, p2931, p2932, p2933, p2934, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn393 : ¬ c2 (node p2859 (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p2935, p2936, p2937, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn394 : ¬ c3 (node p2859 (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p2938, p2939, p2940, p2941, p2942, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn395 : ¬ c4 (node p2859 (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p2943, p2944, p2945, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn396 : ¬ c5 (node p2859 (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p2946, p2947, p2948, p2949, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn392 hn393 hn394 hn395 hn396]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))))
                have hn397 : ¬ c1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p2950, p2951, p2952, p2953, p2954, p2955, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn398 : ¬ c2 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p2956, p2957, p2958, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn399 : ¬ c3 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p2959, p2960, p2961, p2962, p2963, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn400 : ¬ c4 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p2964, p2965, p2966, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn401 : ¬ c5 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p2967, p2968, p2969, p2970, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn397 hn398 hn399 hn400 hn401]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))))
                have hn402 : ¬ c1 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p2971, p2972, p2973, p2974, p2975, p2976, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn403 : ¬ c2 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p2977, p2978, p2979, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn404 : ¬ c3 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p2980, p2981, p2982, p2983, p2984, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn405 : ¬ c4 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p2985, p2986, p2987, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn406 : ¬ c5 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p2988, p2989, p2990, p2991, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn402 hn403 hn404 hn405 hn406]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))))
                have hn407 : ¬ c1 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p2992, p2993, p2994, p2995, p2996, p2997, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn408 : ¬ c2 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p2998, p2999, p3000, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy409 : c3 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node p2859 (node v1 v1)) v1))) := c3_intro v1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) p2413 p2416 p2859
                rw [op_c3 hn407 hn408 hy409]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1)))
                rfl
              · have hn410 : ¬ c5 v2 v3 := by
                  intro h
                  obtain ⟨p3006, p3007, p3008, p3009, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro v2 p3007 (node p3008 p3009)
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hm294 hm323 hm352 hm381 hn410]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node v2 v3) (op v1 v1)) v1))))
                have hn411 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p3036, p3037, p3038, p3039, p3040, p3041, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn412 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p3042, p3043, p3044, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn413 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p3045, p3046, p3047, p3048, p3049, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn414 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p3050, p3051, p3052, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn415 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p3053, p3054, p3055, p3056, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn411 hn412 hn413 hn414 hn415]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (op (node v2 v3) (node v1 v1)) v1))))
                have hn416 : ¬ c1 (node v2 v3) (node v1 v1) := by
                  intro h
                  obtain ⟨p3057, p3058, p3059, p3060, p3061, p3062, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn417 : ¬ c2 (node v2 v3) (node v1 v1) := by
                  intro h
                  obtain ⟨p3063, p3064, p3065, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn418 : ¬ c3 (node v2 v3) (node v1 v1) := by
                  intro h
                  obtain ⟨p3066, p3067, p3068, p3069, p3070, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn419 : ¬ c4 (node v2 v3) (node v1 v1) := by
                  intro h
                  obtain ⟨p3071, p3072, p3073, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn420 : ¬ c5 (node v2 v3) (node v1 v1) := by
                  intro h
                  obtain ⟨p3074, p3075, p3076, p3077, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn416 hn417 hn418 hn419 hn420]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (op (node (node v2 v3) (node v1 v1)) v1))))
                have hn421 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3078, p3079, p3080, p3081, p3082, p3083, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn422 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3084, p3085, p3086, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn423 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3087, p3088, p3089, p3090, p3091, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn424 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3092, p3093, p3094, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn425 : ¬ c5 (node (node v2 v3) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3095, p3096, p3097, p3098, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn421 hn422 hn423 hn424 hn425]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (op (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
                have hn426 : ¬ c1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3099, p3100, p3101, p3102, p3103, p3104, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn427 : ¬ c2 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3105, p3106, p3107, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn428 : ¬ c3 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3108, p3109, p3110, p3111, p3112, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn429 : ¬ c4 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3113, p3114, p3115, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn430 : ¬ c5 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3116, p3117, p3118, p3119, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn426 hn427 hn428 hn429 hn430]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (op (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
                have hn431 : ¬ c1 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3120, p3121, p3122, p3123, p3124, p3125, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn432 : ¬ c2 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3126, p3127, p3128, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn433 : ¬ c3 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3129, p3130, p3131, p3132, p3133, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn434 : ¬ c4 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3134, p3135, p3136, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn435 : ¬ c5 (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3137, p3138, p3139, p3140, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn431 hn432 hn433 hn434 hn435]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (op v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))))
                have hn436 : ¬ c1 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p3141, p3142, p3143, p3144, p3145, p3146, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn437 : ¬ c2 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p3147, p3148, p3149, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy438 : c3 v1 (node (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node (node (node v2 v3) (node v1 v1)) v1))) := c3_intro v1 (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) p2413 p2416 (node v2 v3)
                rw [op_c3 hn436 hn437 hy438]
                show (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1))) = (node (node p2413 (node p2414 (node (node p2415 (node v1 v1)) v1))) (node p2413 (node (node p2416 (node v1 v1)) v1)))
                rfl
      · by_cases hm439 : c4 v1 v0
        · obtain ⟨p3155, p3156, p3157, ea439, eb439⟩ := c4_elim hm439
          have e439_0 : (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = v0 := by grind
          subst e439_0
          have e439_1 : v1 = p3155 := by grind
          subst e439_1
          rw [op_c4 hm1 hm147 hm293 hm439]
          show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (op v2 v3) (op v1 v1)) v1))))
          by_cases hm440 : c1 v2 v3
          · obtain ⟨p3175, p3176, p3177, p3178, p3179, p3180, ea440, eb440⟩ := c1_elim hm440
            have e440_0 : (node (node p3175 (node p3176 p3176)) p3176) = v2 := by grind
            subst e440_0
            have e440_1 : (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node p3176 (node (node p3180 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node (node p3175 (node p3176 p3176)) p3176)))) = v3 := by grind
            subst e440_1
            rw [op_c1 hm440]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (op v1 v1)) v1))))
            have hn441 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p3201, p3202, p3203, p3204, p3205, p3206, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn442 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p3207, p3208, p3209, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn443 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p3210, p3211, p3212, p3213, p3214, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn444 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p3215, p3216, p3217, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn445 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p3218, p3219, p3220, p3221, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn441 hn442 hn443 hn444 hn445]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))))
            have hn446 : ¬ c1 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1) := by
              intro h
              obtain ⟨p3222, p3223, p3224, p3225, p3226, p3227, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn447 : ¬ c2 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1) := by
              intro h
              obtain ⟨p3228, p3229, p3230, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn448 : ¬ c3 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1) := by
              intro h
              obtain ⟨p3231, p3232, p3233, p3234, p3235, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn449 : ¬ c4 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1) := by
              intro h
              obtain ⟨p3236, p3237, p3238, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn450 : ¬ c5 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1) := by
              intro h
              obtain ⟨p3239, p3240, p3241, p3242, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn446 hn447 hn448 hn449 hn450]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))))
            have hn451 : ¬ c1 (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3243, p3244, p3245, p3246, p3247, p3248, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn452 : ¬ c2 (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3249, p3250, p3251, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn453 : ¬ c3 (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3252, p3253, p3254, p3255, p3256, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn454 : ¬ c4 (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3257, p3258, p3259, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn455 : ¬ c5 (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p3260, p3261, p3262, p3263, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn451 hn452 hn453 hn454 hn455]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))))
            have hn456 : ¬ c1 p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3264, p3265, p3266, p3267, p3268, p3269, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn457 : ¬ c2 p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3270, p3271, p3272, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn458 : ¬ c3 p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3273, p3274, p3275, p3276, p3277, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn459 : ¬ c4 p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3278, p3279, p3280, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn460 : ¬ c5 p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p3281, p3282, p3283, p3284, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn456 hn457 hn458 hn459 hn460]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))))
            have hn461 : ¬ c1 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3285, p3286, p3287, p3288, p3289, p3290, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn462 : ¬ c2 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3291, p3292, p3293, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn463 : ¬ c3 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3294, p3295, p3296, p3297, p3298, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn464 : ¬ c4 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3299, p3300, p3301, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn465 : ¬ c5 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p3302, p3303, p3304, p3305, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn461 hn462 hn463 hn464 hn465]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))))
            have hn466 : ¬ c1 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p3306, p3307, p3308, p3309, p3310, p3311, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn467 : ¬ c2 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p3312, p3313, p3314, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy468 : c3 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176))) (node v1 v1)) v1))) := c3_intro v1 p3156 (node v1 p3156) p3157 (node (node p3177 (node (node (node p3175 (node p3176 p3176)) p3176) (node (node p3175 (node p3176 p3176)) p3176))) (node p3178 (node (node p3179 (node p3176 p3176)) p3176)))
            rw [op_c3 hn466 hn467 hy468]
            show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1)))
            rfl
          · by_cases hm469 : c2 v2 v3
            · obtain ⟨p3320, p3321, p3322, ea469, eb469⟩ := c2_elim hm469
              have e469_0 : (node (node p3320 (node p3321 p3321)) p3321) = v2 := by grind
              subst e469_0
              have e469_1 : (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node p3321 (node (node p3322 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321))) (node (node p3320 (node p3321 p3321)) p3321)))) = v3 := by grind
              subst e469_1
              rw [op_c2 hm440 hm469]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (op v1 v1)) v1))))
              have hn470 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p3346, p3347, p3348, p3349, p3350, p3351, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn471 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p3352, p3353, p3354, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn472 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p3355, p3356, p3357, p3358, p3359, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn473 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p3360, p3361, p3362, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn474 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p3363, p3364, p3365, p3366, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn470 hn471 hn472 hn473 hn474]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))))
              have hn475 : ¬ c1 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1) := by
                intro h
                obtain ⟨p3367, p3368, p3369, p3370, p3371, p3372, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn476 : ¬ c2 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1) := by
                intro h
                obtain ⟨p3373, p3374, p3375, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn477 : ¬ c3 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1) := by
                intro h
                obtain ⟨p3376, p3377, p3378, p3379, p3380, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn478 : ¬ c4 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1) := by
                intro h
                obtain ⟨p3381, p3382, p3383, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn479 : ¬ c5 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1) := by
                intro h
                obtain ⟨p3384, p3385, p3386, p3387, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn475 hn476 hn477 hn478 hn479]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))))
              have hn480 : ¬ c1 (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3388, p3389, p3390, p3391, p3392, p3393, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn481 : ¬ c2 (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3394, p3395, p3396, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn482 : ¬ c3 (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3397, p3398, p3399, p3400, p3401, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn483 : ¬ c4 (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3402, p3403, p3404, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn484 : ¬ c5 (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p3405, p3406, p3407, p3408, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn480 hn481 hn482 hn483 hn484]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))))
              have hn485 : ¬ c1 p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3409, p3410, p3411, p3412, p3413, p3414, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn486 : ¬ c2 p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3415, p3416, p3417, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn487 : ¬ c3 p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3418, p3419, p3420, p3421, p3422, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn488 : ¬ c4 p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3423, p3424, p3425, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn489 : ¬ c5 p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p3426, p3427, p3428, p3429, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn485 hn486 hn487 hn488 hn489]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))))
              have hn490 : ¬ c1 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3430, p3431, p3432, p3433, p3434, p3435, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn491 : ¬ c2 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3436, p3437, p3438, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn492 : ¬ c3 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3439, p3440, p3441, p3442, p3443, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn493 : ¬ c4 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3444, p3445, p3446, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn494 : ¬ c5 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p3447, p3448, p3449, p3450, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn490 hn491 hn492 hn493 hn494]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))))
              have hn495 : ¬ c1 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p3451, p3452, p3453, p3454, p3455, p3456, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn496 : ¬ c2 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p3457, p3458, p3459, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy497 : c3 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321)) (node v1 v1)) v1))) := c3_intro v1 p3156 (node v1 p3156) p3157 (node (node (node p3320 (node p3321 p3321)) p3321) (node (node p3320 (node p3321 p3321)) p3321))
              rw [op_c3 hn495 hn496 hy497]
              show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1)))
              rfl
            · by_cases hm498 : c3 v2 v3
              · obtain ⟨p3465, p3466, p3467, p3468, p3469, ea498, eb498⟩ := c3_elim hm498
                have e498_0 : (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node p3466 (node (node p3469 (node v2 v2)) v2))) = v3 := by grind
                subst e498_0
                have e498_1 : v2 = p3465 := by grind
                subst e498_1
                rw [op_c3 hm440 hm469 hm498]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (op v1 v1)) v1))))
                have hn499 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p3498, p3499, p3500, p3501, p3502, p3503, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn500 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p3504, p3505, p3506, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn501 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p3507, p3508, p3509, p3510, p3511, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn502 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p3512, p3513, p3514, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn503 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p3515, p3516, p3517, p3518, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn499 hn500 hn501 hn502 hn503]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn504 : ¬ c1 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3519, p3520, p3521, p3522, p3523, p3524, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn505 : ¬ c2 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3525, p3526, p3527, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn506 : ¬ c3 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3528, p3529, p3530, p3531, p3532, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn507 : ¬ c4 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3533, p3534, p3535, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn508 : ¬ c5 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p3536, p3537, p3538, p3539, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn504 hn505 hn506 hn507 hn508]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn509 : ¬ c1 (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3540, p3541, p3542, p3543, p3544, p3545, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn510 : ¬ c2 (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3546, p3547, p3548, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn511 : ¬ c3 (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3549, p3550, p3551, p3552, p3553, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn512 : ¬ c4 (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3554, p3555, p3556, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn513 : ¬ c5 (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p3557, p3558, p3559, p3560, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn509 hn510 hn511 hn512 hn513]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn514 : ¬ c1 p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3561, p3562, p3563, p3564, p3565, p3566, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn515 : ¬ c2 p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3567, p3568, p3569, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn516 : ¬ c3 p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3570, p3571, p3572, p3573, p3574, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn517 : ¬ c4 p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3575, p3576, p3577, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn518 : ¬ c5 p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p3578, p3579, p3580, p3581, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn514 hn515 hn516 hn517 hn518]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn519 : ¬ c1 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3582, p3583, p3584, p3585, p3586, p3587, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn520 : ¬ c2 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3588, p3589, p3590, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn521 : ¬ c3 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3591, p3592, p3593, p3594, p3595, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn522 : ¬ c4 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3596, p3597, p3598, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn523 : ¬ c5 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p3599, p3600, p3601, p3602, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn519 hn520 hn521 hn522 hn523]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn524 : ¬ c1 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p3603, p3604, p3605, p3606, p3607, p3608, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn525 : ¬ c2 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p3609, p3610, p3611, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy526 : c3 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2))) (node v1 v1)) v1))) := c3_intro v1 p3156 (node v1 p3156) p3157 (node p3466 (node p3467 (node (node p3468 (node v2 v2)) v2)))
                rw [op_c3 hn524 hn525 hy526]
                show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1)))
                rfl
              · by_cases hm527 : c4 v2 v3
                · obtain ⟨p3617, p3618, p3619, ea527, eb527⟩ := c4_elim hm527
                  have e527_0 : (node p3618 (node (node v2 p3618) (node (node p3619 (node v2 v2)) v2))) = v3 := by grind
                  subst e527_0
                  have e527_1 : v2 = p3617 := by grind
                  subst e527_1
                  rw [op_c4 hm440 hm469 hm498 hm527]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op p3618 (op v1 v1)) v1))))
                  have hn528 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p3651, p3652, p3653, p3654, p3655, p3656, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn529 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p3657, p3658, p3659, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn530 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p3660, p3661, p3662, p3663, p3664, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn531 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p3665, p3666, p3667, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn532 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p3668, p3669, p3670, p3671, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn528 hn529 hn530 hn531 hn532]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op p3618 (node v1 v1)) v1))))
                  have hn533 : ¬ c1 p3618 (node v1 v1) := by
                    intro h
                    obtain ⟨p3672, p3673, p3674, p3675, p3676, p3677, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn534 : ¬ c2 p3618 (node v1 v1) := by
                    intro h
                    obtain ⟨p3678, p3679, p3680, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn535 : ¬ c3 p3618 (node v1 v1) := by
                    intro h
                    obtain ⟨p3681, p3682, p3683, p3684, p3685, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn536 : ¬ c4 p3618 (node v1 v1) := by
                    intro h
                    obtain ⟨p3686, p3687, p3688, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn537 : ¬ c5 p3618 (node v1 v1) := by
                    intro h
                    obtain ⟨p3689, p3690, p3691, p3692, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn533 hn534 hn535 hn536 hn537]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (node p3618 (node v1 v1)) v1))))
                  have hn538 : ¬ c1 (node p3618 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3693, p3694, p3695, p3696, p3697, p3698, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn539 : ¬ c2 (node p3618 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3699, p3700, p3701, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn540 : ¬ c3 (node p3618 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3702, p3703, p3704, p3705, p3706, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn541 : ¬ c4 (node p3618 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3707, p3708, p3709, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn542 : ¬ c5 (node p3618 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3710, p3711, p3712, p3713, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn538 hn539 hn540 hn541 hn542]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (node (node p3618 (node v1 v1)) v1))))
                  have hn543 : ¬ c1 p3156 (node (node p3618 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3714, p3715, p3716, p3717, p3718, p3719, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn544 : ¬ c2 p3156 (node (node p3618 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3720, p3721, p3722, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn545 : ¬ c3 p3156 (node (node p3618 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3723, p3724, p3725, p3726, p3727, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn546 : ¬ c4 p3156 (node (node p3618 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3728, p3729, p3730, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn547 : ¬ c5 p3156 (node (node p3618 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3731, p3732, p3733, p3734, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn543 hn544 hn545 hn546 hn547]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1))))
                  have hn548 : ¬ c1 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3735, p3736, p3737, p3738, p3739, p3740, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn549 : ¬ c2 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3741, p3742, p3743, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn550 : ¬ c3 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3744, p3745, p3746, p3747, p3748, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn551 : ¬ c4 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3749, p3750, p3751, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn552 : ¬ c5 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3752, p3753, p3754, p3755, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn548 hn549 hn550 hn551 hn552]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1))))
                  have hn553 : ¬ c1 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p3756, p3757, p3758, p3759, p3760, p3761, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn554 : ¬ c2 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p3762, p3763, p3764, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy555 : c3 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node p3618 (node v1 v1)) v1))) := c3_intro v1 p3156 (node v1 p3156) p3157 p3618
                  rw [op_c3 hn553 hn554 hy555]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1)))
                  rfl
                · have hn556 : ¬ c5 v2 v3 := by
                    intro h
                    obtain ⟨p3770, p3771, p3772, p3773, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro v2 p3771 (node p3772 p3773)
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm440 hm469 hm498 hm527 hn556]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node v2 v3) (op v1 v1)) v1))))
                  have hn557 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p3805, p3806, p3807, p3808, p3809, p3810, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn558 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p3811, p3812, p3813, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn559 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p3814, p3815, p3816, p3817, p3818, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn560 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p3819, p3820, p3821, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn561 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p3822, p3823, p3824, p3825, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn557 hn558 hn559 hn560 hn561]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (op (node v2 v3) (node v1 v1)) v1))))
                  have hn562 : ¬ c1 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3826, p3827, p3828, p3829, p3830, p3831, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn563 : ¬ c2 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3832, p3833, p3834, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn564 : ¬ c3 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3835, p3836, p3837, p3838, p3839, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn565 : ¬ c4 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3840, p3841, p3842, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn566 : ¬ c5 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p3843, p3844, p3845, p3846, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn562 hn563 hn564 hn565 hn566]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (op (node (node v2 v3) (node v1 v1)) v1))))
                  have hn567 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3847, p3848, p3849, p3850, p3851, p3852, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn568 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3853, p3854, p3855, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn569 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3856, p3857, p3858, p3859, p3860, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn570 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3861, p3862, p3863, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn571 : ¬ c5 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p3864, p3865, p3866, p3867, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn567 hn568 hn569 hn570 hn571]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (op p3156 (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn572 : ¬ c1 p3156 (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3868, p3869, p3870, p3871, p3872, p3873, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn573 : ¬ c2 p3156 (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3874, p3875, p3876, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn574 : ¬ c3 p3156 (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3877, p3878, p3879, p3880, p3881, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn575 : ¬ c4 p3156 (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3882, p3883, p3884, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn576 : ¬ c5 p3156 (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p3885, p3886, p3887, p3888, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn572 hn573 hn574 hn575 hn576]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (op (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn577 : ¬ c1 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3889, p3890, p3891, p3892, p3893, p3894, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn578 : ¬ c2 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3895, p3896, p3897, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn579 : ¬ c3 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3898, p3899, p3900, p3901, p3902, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn580 : ¬ c4 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3903, p3904, p3905, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn581 : ¬ c5 (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p3906, p3907, p3908, p3909, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn577 hn578 hn579 hn580 hn581]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (op v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn582 : ¬ c1 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p3910, p3911, p3912, p3913, p3914, p3915, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn583 : ¬ c2 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p3916, p3917, p3918, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy584 : c3 v1 (node (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) (node p3156 (node (node (node v2 v3) (node v1 v1)) v1))) := c3_intro v1 p3156 (node v1 p3156) p3157 (node v2 v3)
                  rw [op_c3 hn582 hn583 hy584]
                  show (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1))) = (node p3156 (node (node v1 p3156) (node (node p3157 (node v1 v1)) v1)))
                  rfl
        · have hn585 : ¬ c5 v1 v0 := by
            intro h
            obtain ⟨p3924, p3925, p3926, p3927, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c4_intro v1 p3925 (node p3926 p3927)
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm1 hm147 hm293 hm439 hn585]
          show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (op v2 v3) (op v1 v1)) v1))))
          by_cases hm586 : c1 v2 v3
          · obtain ⟨p3945, p3946, p3947, p3948, p3949, p3950, ea586, eb586⟩ := c1_elim hm586
            have e586_0 : (node (node p3945 (node p3946 p3946)) p3946) = v2 := by grind
            subst e586_0
            have e586_1 : (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node p3946 (node (node p3950 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node (node p3945 (node p3946 p3946)) p3946)))) = v3 := by grind
            subst e586_1
            rw [op_c1 hm586]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (op v1 v1)) v1))))
            have hn587 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p3974, p3975, p3976, p3977, p3978, p3979, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn588 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p3980, p3981, p3982, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn589 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p3983, p3984, p3985, p3986, p3987, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn590 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p3988, p3989, p3990, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn591 : ¬ c5 v1 v1 := by
              intro h
              obtain ⟨p3991, p3992, p3993, p3994, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn587 hn588 hn589 hn590 hn591]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))))
            have hn592 : ¬ c1 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1) := by
              intro h
              obtain ⟨p3995, p3996, p3997, p3998, p3999, p4000, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn593 : ¬ c2 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1) := by
              intro h
              obtain ⟨p4001, p4002, p4003, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn594 : ¬ c3 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1) := by
              intro h
              obtain ⟨p4004, p4005, p4006, p4007, p4008, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn595 : ¬ c4 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1) := by
              intro h
              obtain ⟨p4009, p4010, p4011, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn596 : ¬ c5 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1) := by
              intro h
              obtain ⟨p4012, p4013, p4014, p4015, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn592 hn593 hn594 hn595 hn596]
            show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))))
            have hn597 : ¬ c1 (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p4016, p4017, p4018, p4019, p4020, p4021, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn598 : ¬ c2 (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p4022, p4023, p4024, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn599 : ¬ c3 (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p4025, p4026, p4027, p4028, p4029, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn600 : ¬ c4 (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p4030, p4031, p4032, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn601 : ¬ c5 (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1 := by
              intro h
              obtain ⟨p4033, p4034, p4035, p4036, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn597 hn598 hn599 hn600 hn601]
            show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))))
            have hn602 : ¬ c1 (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p4037, p4038, p4039, p4040, p4041, p4042, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn603 : ¬ c2 (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p4043, p4044, p4045, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn604 : ¬ c3 (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p4046, p4047, p4048, p4049, p4050, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn605 : ¬ c4 (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p4051, p4052, p4053, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn606 : ¬ c5 (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1) := by
              intro h
              obtain ⟨p4054, p4055, p4056, p4057, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn602 hn603 hn604 hn605 hn606]
            show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))))
            have hn607 : ¬ c1 v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p4058, p4059, p4060, p4061, p4062, p4063, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn608 : ¬ c2 v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p4064, p4065, p4066, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn609 : ¬ c3 v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p4067, p4068, p4069, p4070, p4071, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn610 : ¬ c4 v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p4072, p4073, p4074, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn611 : ¬ c5 v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1)) := by
              intro h
              obtain ⟨p4075, p4076, p4077, p4078, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn607 hn608 hn609 hn610 hn611]
            show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))))
            have hn612 : ¬ c1 v1 (node v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p4079, p4080, p4081, p4082, p4083, p4084, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn613 : ¬ c2 v1 (node v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p4085, p4086, p4087, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn614 : ¬ c3 v1 (node v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))) := by
              intro h
              obtain ⟨p4088, p4089, p4090, p4091, p4092, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy615 : c4 v1 (node v0 (node (node v1 v0) (node (node (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946))) (node v1 v1)) v1))) := c4_intro v1 v0 (node (node p3947 (node (node (node p3945 (node p3946 p3946)) p3946) (node (node p3945 (node p3946 p3946)) p3946))) (node p3948 (node (node p3949 (node p3946 p3946)) p3946)))
            rw [op_c4 hn612 hn613 hn614 hy615]
            show v0 = v0
            rfl
          · by_cases hm616 : c2 v2 v3
            · obtain ⟨p4096, p4097, p4098, ea616, eb616⟩ := c2_elim hm616
              have e616_0 : (node (node p4096 (node p4097 p4097)) p4097) = v2 := by grind
              subst e616_0
              have e616_1 : (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node p4097 (node (node p4098 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097))) (node (node p4096 (node p4097 p4097)) p4097)))) = v3 := by grind
              subst e616_1
              rw [op_c2 hm586 hm616]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (op v1 v1)) v1))))
              have hn617 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p4125, p4126, p4127, p4128, p4129, p4130, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn618 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p4131, p4132, p4133, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn619 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p4134, p4135, p4136, p4137, p4138, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn620 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p4139, p4140, p4141, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn621 : ¬ c5 v1 v1 := by
                intro h
                obtain ⟨p4142, p4143, p4144, p4145, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn617 hn618 hn619 hn620 hn621]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))))
              have hn622 : ¬ c1 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1) := by
                intro h
                obtain ⟨p4146, p4147, p4148, p4149, p4150, p4151, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn623 : ¬ c2 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1) := by
                intro h
                obtain ⟨p4152, p4153, p4154, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn624 : ¬ c3 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1) := by
                intro h
                obtain ⟨p4155, p4156, p4157, p4158, p4159, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn625 : ¬ c4 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1) := by
                intro h
                obtain ⟨p4160, p4161, p4162, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn626 : ¬ c5 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1) := by
                intro h
                obtain ⟨p4163, p4164, p4165, p4166, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn622 hn623 hn624 hn625 hn626]
              show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))))
              have hn627 : ¬ c1 (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4167, p4168, p4169, p4170, p4171, p4172, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn628 : ¬ c2 (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4173, p4174, p4175, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn629 : ¬ c3 (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4176, p4177, p4178, p4179, p4180, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn630 : ¬ c4 (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4181, p4182, p4183, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn631 : ¬ c5 (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1 := by
                intro h
                obtain ⟨p4184, p4185, p4186, p4187, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn627 hn628 hn629 hn630 hn631]
              show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))))
              have hn632 : ¬ c1 (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4188, p4189, p4190, p4191, p4192, p4193, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn633 : ¬ c2 (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4194, p4195, p4196, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn634 : ¬ c3 (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4197, p4198, p4199, p4200, p4201, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn635 : ¬ c4 (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4202, p4203, p4204, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn636 : ¬ c5 (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1) := by
                intro h
                obtain ⟨p4205, p4206, p4207, p4208, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn632 hn633 hn634 hn635 hn636]
              show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))))
              have hn637 : ¬ c1 v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p4209, p4210, p4211, p4212, p4213, p4214, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn638 : ¬ c2 v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p4215, p4216, p4217, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn639 : ¬ c3 v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p4218, p4219, p4220, p4221, p4222, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn640 : ¬ c4 v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p4223, p4224, p4225, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn641 : ¬ c5 v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1)) := by
                intro h
                obtain ⟨p4226, p4227, p4228, p4229, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn637 hn638 hn639 hn640 hn641]
              show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))))
              have hn642 : ¬ c1 v1 (node v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p4230, p4231, p4232, p4233, p4234, p4235, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn643 : ¬ c2 v1 (node v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p4236, p4237, p4238, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn644 : ¬ c3 v1 (node v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))) := by
                intro h
                obtain ⟨p4239, p4240, p4241, p4242, p4243, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy645 : c4 v1 (node v0 (node (node v1 v0) (node (node (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097)) (node v1 v1)) v1))) := c4_intro v1 v0 (node (node (node p4096 (node p4097 p4097)) p4097) (node (node p4096 (node p4097 p4097)) p4097))
              rw [op_c4 hn642 hn643 hn644 hy645]
              show v0 = v0
              rfl
            · by_cases hm646 : c3 v2 v3
              · obtain ⟨p4247, p4248, p4249, p4250, p4251, ea646, eb646⟩ := c3_elim hm646
                have e646_0 : (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node p4248 (node (node p4251 (node v2 v2)) v2))) = v3 := by grind
                subst e646_0
                have e646_1 : v2 = p4247 := by grind
                subst e646_1
                rw [op_c3 hm586 hm616 hm646]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (op v1 v1)) v1))))
                have hn647 : ¬ c1 v1 v1 := by
                  intro h
                  obtain ⟨p4283, p4284, p4285, p4286, p4287, p4288, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn648 : ¬ c2 v1 v1 := by
                  intro h
                  obtain ⟨p4289, p4290, p4291, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn649 : ¬ c3 v1 v1 := by
                  intro h
                  obtain ⟨p4292, p4293, p4294, p4295, p4296, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn650 : ¬ c4 v1 v1 := by
                  intro h
                  obtain ⟨p4297, p4298, p4299, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn651 : ¬ c5 v1 v1 := by
                  intro h
                  obtain ⟨p4300, p4301, p4302, p4303, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn647 hn648 hn649 hn650 hn651]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn652 : ¬ c1 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4304, p4305, p4306, p4307, p4308, p4309, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn653 : ¬ c2 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4310, p4311, p4312, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn654 : ¬ c3 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4313, p4314, p4315, p4316, p4317, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn655 : ¬ c4 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4318, p4319, p4320, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn656 : ¬ c5 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1) := by
                  intro h
                  obtain ⟨p4321, p4322, p4323, p4324, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn652 hn653 hn654 hn655 hn656]
                show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn657 : ¬ c1 (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p4325, p4326, p4327, p4328, p4329, p4330, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn658 : ¬ c2 (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p4331, p4332, p4333, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn659 : ¬ c3 (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p4334, p4335, p4336, p4337, p4338, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn660 : ¬ c4 (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p4339, p4340, p4341, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn661 : ¬ c5 (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1 := by
                  intro h
                  obtain ⟨p4342, p4343, p4344, p4345, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn657 hn658 hn659 hn660 hn661]
                show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn662 : ¬ c1 (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p4346, p4347, p4348, p4349, p4350, p4351, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn663 : ¬ c2 (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p4352, p4353, p4354, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn664 : ¬ c3 (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p4355, p4356, p4357, p4358, p4359, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn665 : ¬ c4 (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p4360, p4361, p4362, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn666 : ¬ c5 (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1) := by
                  intro h
                  obtain ⟨p4363, p4364, p4365, p4366, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn662 hn663 hn664 hn665 hn666]
                show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn667 : ¬ c1 v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p4367, p4368, p4369, p4370, p4371, p4372, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn668 : ¬ c2 v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p4373, p4374, p4375, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn669 : ¬ c3 v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p4376, p4377, p4378, p4379, p4380, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn670 : ¬ c4 v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p4381, p4382, p4383, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn671 : ¬ c5 v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1)) := by
                  intro h
                  obtain ⟨p4384, p4385, p4386, p4387, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn667 hn668 hn669 hn670 hn671]
                show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))))
                have hn672 : ¬ c1 v1 (node v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p4388, p4389, p4390, p4391, p4392, p4393, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn673 : ¬ c2 v1 (node v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p4394, p4395, p4396, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn674 : ¬ c3 v1 (node v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))) := by
                  intro h
                  obtain ⟨p4397, p4398, p4399, p4400, p4401, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy675 : c4 v1 (node v0 (node (node v1 v0) (node (node (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2))) (node v1 v1)) v1))) := c4_intro v1 v0 (node p4248 (node p4249 (node (node p4250 (node v2 v2)) v2)))
                rw [op_c4 hn672 hn673 hn674 hy675]
                show v0 = v0
                rfl
              · by_cases hm676 : c4 v2 v3
                · obtain ⟨p4405, p4406, p4407, ea676, eb676⟩ := c4_elim hm676
                  have e676_0 : (node p4406 (node (node v2 p4406) (node (node p4407 (node v2 v2)) v2))) = v3 := by grind
                  subst e676_0
                  have e676_1 : v2 = p4405 := by grind
                  subst e676_1
                  rw [op_c4 hm586 hm616 hm646 hm676]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op p4406 (op v1 v1)) v1))))
                  have hn677 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p4442, p4443, p4444, p4445, p4446, p4447, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn678 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p4448, p4449, p4450, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn679 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p4451, p4452, p4453, p4454, p4455, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn680 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p4456, p4457, p4458, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn681 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p4459, p4460, p4461, p4462, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn677 hn678 hn679 hn680 hn681]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op p4406 (node v1 v1)) v1))))
                  have hn682 : ¬ c1 p4406 (node v1 v1) := by
                    intro h
                    obtain ⟨p4463, p4464, p4465, p4466, p4467, p4468, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn683 : ¬ c2 p4406 (node v1 v1) := by
                    intro h
                    obtain ⟨p4469, p4470, p4471, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn684 : ¬ c3 p4406 (node v1 v1) := by
                    intro h
                    obtain ⟨p4472, p4473, p4474, p4475, p4476, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn685 : ¬ c4 p4406 (node v1 v1) := by
                    intro h
                    obtain ⟨p4477, p4478, p4479, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn686 : ¬ c5 p4406 (node v1 v1) := by
                    intro h
                    obtain ⟨p4480, p4481, p4482, p4483, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn682 hn683 hn684 hn685 hn686]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (node p4406 (node v1 v1)) v1))))
                  have hn687 : ¬ c1 (node p4406 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4484, p4485, p4486, p4487, p4488, p4489, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn688 : ¬ c2 (node p4406 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4490, p4491, p4492, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn689 : ¬ c3 (node p4406 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4493, p4494, p4495, p4496, p4497, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn690 : ¬ c4 (node p4406 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4498, p4499, p4500, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn691 : ¬ c5 (node p4406 (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4501, p4502, p4503, p4504, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn687 hn688 hn689 hn690 hn691]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (node (node p4406 (node v1 v1)) v1))))
                  have hn692 : ¬ c1 (node v1 v0) (node (node p4406 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4505, p4506, p4507, p4508, p4509, p4510, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn693 : ¬ c2 (node v1 v0) (node (node p4406 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4511, p4512, p4513, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn694 : ¬ c3 (node v1 v0) (node (node p4406 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4514, p4515, p4516, p4517, p4518, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn695 : ¬ c4 (node v1 v0) (node (node p4406 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4519, p4520, p4521, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn696 : ¬ c5 (node v1 v0) (node (node p4406 (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4522, p4523, p4524, p4525, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn692 hn693 hn694 hn695 hn696]
                  show v0 = (op v1 (op v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))))
                  have hn697 : ¬ c1 v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4526, p4527, p4528, p4529, p4530, p4531, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn698 : ¬ c2 v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4532, p4533, p4534, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn699 : ¬ c3 v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4535, p4536, p4537, p4538, p4539, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn700 : ¬ c4 v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4540, p4541, p4542, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn701 : ¬ c5 v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4543, p4544, p4545, p4546, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn697 hn698 hn699 hn700 hn701]
                  show v0 = (op v1 (node v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))))
                  have hn702 : ¬ c1 v1 (node v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4547, p4548, p4549, p4550, p4551, p4552, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn703 : ¬ c2 v1 (node v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4553, p4554, p4555, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn704 : ¬ c3 v1 (node v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4556, p4557, p4558, p4559, p4560, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy705 : c4 v1 (node v0 (node (node v1 v0) (node (node p4406 (node v1 v1)) v1))) := c4_intro v1 v0 p4406
                  rw [op_c4 hn702 hn703 hn704 hy705]
                  show v0 = v0
                  rfl
                · have hn706 : ¬ c5 v2 v3 := by
                    intro h
                    obtain ⟨p4564, p4565, p4566, p4567, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro v2 p4565 (node p4566 p4567)
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm586 hm616 hm646 hm676 hn706]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node v2 v3) (op v1 v1)) v1))))
                  have hn707 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p4602, p4603, p4604, p4605, p4606, p4607, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn708 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p4608, p4609, p4610, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn709 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p4611, p4612, p4613, p4614, p4615, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn710 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p4616, p4617, p4618, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn711 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p4619, p4620, p4621, p4622, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn707 hn708 hn709 hn710 hn711]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (op (node v2 v3) (node v1 v1)) v1))))
                  have hn712 : ¬ c1 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p4623, p4624, p4625, p4626, p4627, p4628, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn713 : ¬ c2 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p4629, p4630, p4631, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn714 : ¬ c3 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p4632, p4633, p4634, p4635, p4636, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn715 : ¬ c4 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p4637, p4638, p4639, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn716 : ¬ c5 (node v2 v3) (node v1 v1) := by
                    intro h
                    obtain ⟨p4640, p4641, p4642, p4643, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn712 hn713 hn714 hn715 hn716]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (op (node (node v2 v3) (node v1 v1)) v1))))
                  have hn717 : ¬ c1 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4644, p4645, p4646, p4647, p4648, p4649, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn718 : ¬ c2 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4650, p4651, p4652, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn719 : ¬ c3 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4653, p4654, p4655, p4656, p4657, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn720 : ¬ c4 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4658, p4659, p4660, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn721 : ¬ c5 (node (node v2 v3) (node v1 v1)) v1 := by
                    intro h
                    obtain ⟨p4661, p4662, p4663, p4664, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn717 hn718 hn719 hn720 hn721]
                  show v0 = (op v1 (op v0 (op (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn722 : ¬ c1 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4665, p4666, p4667, p4668, p4669, p4670, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn723 : ¬ c2 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4671, p4672, p4673, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn724 : ¬ c3 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4674, p4675, p4676, p4677, p4678, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn725 : ¬ c4 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4679, p4680, p4681, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn726 : ¬ c5 (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1) := by
                    intro h
                    obtain ⟨p4682, p4683, p4684, p4685, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn722 hn723 hn724 hn725 hn726]
                  show v0 = (op v1 (op v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn727 : ¬ c1 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4686, p4687, p4688, p4689, p4690, p4691, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn728 : ¬ c2 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4692, p4693, p4694, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn729 : ¬ c3 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4695, p4696, p4697, p4698, p4699, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn730 : ¬ c4 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4700, p4701, p4702, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn731 : ¬ c5 v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1)) := by
                    intro h
                    obtain ⟨p4703, p4704, p4705, p4706, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn727 hn728 hn729 hn730 hn731]
                  show v0 = (op v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))))
                  have hn732 : ¬ c1 v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4707, p4708, p4709, p4710, p4711, p4712, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn733 : ¬ c2 v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4713, p4714, p4715, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn734 : ¬ c3 v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))) := by
                    intro h
                    obtain ⟨p4716, p4717, p4718, p4719, p4720, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy735 : c4 v1 (node v0 (node (node v1 v0) (node (node (node v2 v3) (node v1 v1)) v1))) := c4_intro v1 v0 (node v2 v3)
                  rw [op_c4 hn732 hn733 hn734 hy735]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A59acb6d89b

#print axioms MDLab.TermModel.A59acb6d89b.law
