/-!
# A term model for  x = ((y*((x*x)*((z*w)*z)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Af309262eb2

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) v2))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 v3) v2))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v3 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1)
    have hn6 : ¬ c1 (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1017, p1018, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1)
    have hn10 : ¬ c1 (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c3 (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c4 (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11 hn12 hn13]
    show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1)
    have hn14 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
      intro h
      obtain ⟨p1043, p1044, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm15 : c2 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))
    · obtain ⟨p1045, p1046, p1047, p1048, ea15, eb15⟩ := c2_elim hm15
      have e15_0 : (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = v0 := by grind
      subst e15_0
      have e15_1 : (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) = v1 := by grind
      subst e15_1
      have e15_2 : (node p1013 p1013) = p1014 := by grind
      subst e15_2
      have e15_3 : (node p1013 p1013) = p1045 := by grind
      subst e15_3
      have e15_4 : (node p1013 p1013) = p1046 := by grind
      subst e15_4
      have e15_5 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))) = p1047 := by grind
      subst e15_5
      have e15_6 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))) = p1048 := by grind
      subst e15_6
      rw [op_c2 hn14 hm15]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = (op (op (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))))
      have hn16 : ¬ c1 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) := by
        intro h
        obtain ⟨p1053, p1054, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c2 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c3 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) := by
        intro h
        obtain ⟨p1059, p1060, p1061, p1062, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c4 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn16 hn17 hn18 hn19]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = (op (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))))
      have hy20 : c1 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) := c1_intro (node p1013 p1013) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))
      rw [op_c1 hy20]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = (node (node (node p1013 p1013) (node p1013 p1013)) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))
      rfl
    · by_cases hm21 : c3 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))
      · obtain ⟨p1068, p1069, p1070, p1071, ea21, eb21⟩ := c3_elim hm21
        have e21_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) = v1 := by grind
        subst e21_0
        have e21_1 : (node (node v0 v0) (node v0 v0)) = p1013 := by grind
        subst e21_1
        have e21_2 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p1014 := by grind
        subst e21_2
        have e21_3 : (node v0 v0) = p1068 := by grind
        subst e21_3
        have e21_4 : (node v0 v0) = p1069 := by grind
        subst e21_4
        have e21_5 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p1070 := by grind
        subst e21_5
        have e21_6 : (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) = p1071 := by grind
        subst e21_6
        rw [op_c3 hn14 hm15 hm21]
        show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))))
        have hn22 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1080, p1081, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23 hn24 hn25]
        show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))))
        have hn26 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1093, p1094, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
          intro h
          obtain ⟨p1095, p1096, p1097, p1098, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy28 : c3 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := c3_intro (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node v0 v0) v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))
        rw [op_c3 hn26 hn27 hy28]
        show v0 = v0
        rfl
      · by_cases hm29 : c4 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))
        · obtain ⟨p1103, p1104, p1105, ea29, eb29⟩ := c4_elim hm29
          have e29_0 : (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) = v1 := by grind
          subst e29_0
          have e29_1 : (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) = p1103 := by grind
          subst e29_1
          rw [op_c4 hn14 hm15 hm21 hm29]
          show v0 = (op (op p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))
          have hn30 : ¬ c1 p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
            intro h
            obtain ⟨p1117, p1118, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c2 p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
            intro h
            obtain ⟨p1119, p1120, p1121, p1122, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn32 : ¬ c3 p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
            intro h
            obtain ⟨p1123, p1124, p1125, p1126, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn33 : ¬ c4 p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
            intro h
            obtain ⟨p1127, p1128, p1129, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn30 hn31 hn32 hn33]
          show v0 = (op (node p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))
          have hn34 : ¬ c1 (node p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
            intro h
            obtain ⟨p1130, p1131, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy35 : c2 (node p1104 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node p1104 p1104) p1105)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := c2_intro p1104 v0 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1105
          rw [op_c2 hn34 hy35]
          show v0 = v0
          rfl
        · rw [op_free hn14 hm15 hm21 hm29]
          show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1)
          have hn36 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1 := by
            intro h
            obtain ⟨p1136, p1137, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1 := by
            intro h
            obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn38 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1 := by
            intro h
            obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1 := by
            intro h
            obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn36 hn37 hn38 hn39]
          show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1)
          have hn40 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1 := by
            intro h
            obtain ⟨p1149, p1150, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn41 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1 := by
            intro h
            obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1 := by
            intro h
            obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy43 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) v1) v1 := c4_intro v1 v0 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))
          rw [op_c4 hn40 hn41 hn42 hy43]
          show v0 = v0
          rfl
  · by_cases hm44 : c2 v2 v3
    · obtain ⟨p1162, p1163, p1164, p1165, ea44, eb44⟩ := c2_elim hm44
      have e44_0 : (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))) = v2 := by grind
      subst e44_0
      have e44_1 : (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)) = v3 := by grind
      subst e44_1
      rw [op_c2 hm5 hm44]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1)
      have hn45 : ¬ c1 p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))) := by
        intro h
        obtain ⟨p1172, p1173, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c2 p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))) := by
        intro h
        obtain ⟨p1174, p1175, p1176, p1177, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c3 p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))) := by
        intro h
        obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c4 p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))) := by
        intro h
        obtain ⟨p1182, p1183, p1184, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn45 hn46 hn47 hn48]
      show v0 = (op (op (op v1 (op (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1)
      have hn49 : ¬ c1 (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))) := by
        intro h
        obtain ⟨p1185, p1186, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c2 (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))) := by
        intro h
        obtain ⟨p1187, p1188, p1189, p1190, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c3 (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))) := by
        intro h
        obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c4 (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))) := by
        intro h
        obtain ⟨p1195, p1196, p1197, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn49 hn50 hn51 hn52]
      show v0 = (op (op (op v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1)
      have hn53 : ¬ c1 v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) := by
        intro h
        obtain ⟨p1198, p1199, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm54 : c2 v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))
      · obtain ⟨p1200, p1201, p1202, p1203, ea54, eb54⟩ := c2_elim hm54
        have e54_0 : (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) = v0 := by grind
        subst e54_0
        have e54_1 : (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) = v1 := by grind
        subst e54_1
        have e54_2 : (node p1200 p1200) = p1163 := by grind
        subst e54_2
        have e54_3 : p1200 = p1201 := by grind
        subst e54_3
        have e54_4 : (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))) = p1202 := by grind
        subst e54_4
        have e54_5 : (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))) = p1203 := by grind
        subst e54_5
        rw [op_c2 hn53 hm54]
        show (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) = (op (op p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))))) (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))))
        have hn55 : ¬ c1 p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) := by
          intro h
          obtain ⟨p1210, p1211, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c2 p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) := by
          intro h
          obtain ⟨p1212, p1213, p1214, p1215, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c3 p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) := by
          intro h
          obtain ⟨p1216, p1217, p1218, p1219, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c4 p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) := by
          intro h
          obtain ⟨p1220, p1221, p1222, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn55 hn56 hn57 hn58]
        show (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) = (op (node p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))))) (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))))
        have hy59 : c1 (node p1200 (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))))) (node p1200 (node (node (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))) (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))))) := c1_intro p1200 (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))
        rw [op_c1 hy59]
        show (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164)))) = (node (node p1200 p1200) (node p1162 (node (node (node (node (node p1200 p1200) (node p1200 p1200)) p1164) (node (node p1162 p1162) p1165)) (node (node (node p1200 p1200) (node p1200 p1200)) p1164))))
        rfl
      · by_cases hm60 : c3 v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))
        · obtain ⟨p1225, p1226, p1227, p1228, ea60, eb60⟩ := c3_elim hm60
          have e60_0 : (node (node p1225 p1225) (node p1225 p1225)) = v0 := by grind
          subst e60_0
          have e60_1 : (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) = v1 := by grind
          subst e60_1
          have e60_2 : (node p1225 p1225) = p1162 := by grind
          subst e60_2
          have e60_3 : (node p1225 p1225) = p1163 := by grind
          subst e60_3
          have e60_4 : (node (node p1225 p1225) (node p1225 p1225)) = p1164 := by grind
          subst e60_4
          have e60_5 : (node (node p1225 p1225) (node p1225 p1225)) = p1165 := by grind
          subst e60_5
          have e60_6 : (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) = p1226 := by grind
          subst e60_6
          have e60_7 : p1225 = p1227 := by grind
          subst e60_7
          have e60_8 : (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) = p1228 := by grind
          subst e60_8
          rw [op_c3 hn53 hm54 hm60]
          show (node (node p1225 p1225) (node p1225 p1225)) = (op (op p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))))))) (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))))
          have hn61 : ¬ c1 p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1239, p1240, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1241, p1242, p1243, p1244, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1245, p1246, p1247, p1248, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c4 p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1249, p1250, p1251, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63 hn64]
          show (node (node p1225 p1225) (node p1225 p1225)) = (op (node p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))))))) (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))))
          have hn65 : ¬ c1 (node p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))))))) (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1252, p1253, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c2 (node p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))))))) (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := by
            intro h
            obtain ⟨p1254, p1255, p1256, p1257, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy67 : c3 (node p1225 (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))))))) (node p1225 (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node p1225 p1225) (node (node p1225 p1225) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))))))) := c3_intro p1225 p1225 (node (node p1225 p1225) (node p1225 p1225)) (node (node (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225)))) (node (node (node p1225 p1225) (node p1225 p1225)) (node (node p1225 p1225) (node p1225 p1225))))
          rw [op_c3 hn65 hn66 hy67]
          show (node (node p1225 p1225) (node p1225 p1225)) = (node (node p1225 p1225) (node p1225 p1225))
          rfl
        · by_cases hm68 : c4 v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))
          · obtain ⟨p1262, p1263, p1264, ea68, eb68⟩ := c4_elim hm68
            have e68_0 : (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) = v1 := by grind
            subst e68_0
            have e68_1 : (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) = p1262 := by grind
            subst e68_1
            rw [op_c4 hn53 hm54 hm60 hm68]
            show v0 = (op (op p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))))) (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))))
            have hn69 : ¬ c1 p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := by
              intro h
              obtain ⟨p1278, p1279, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn70 : ¬ c2 p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := by
              intro h
              obtain ⟨p1280, p1281, p1282, p1283, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c3 p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := by
              intro h
              obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c4 p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := by
              intro h
              obtain ⟨p1288, p1289, p1290, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn69 hn70 hn71 hn72]
            show v0 = (op (node p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))))) (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))))
            have hn73 : ¬ c1 (node p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))))) (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := by
              intro h
              obtain ⟨p1291, p1292, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy74 : c2 (node p1263 (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))))) (node (node (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))) (node (node p1263 p1263) p1264)) (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) := c2_intro p1263 v0 (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))) p1264
            rw [op_c2 hn73 hy74]
            show v0 = v0
            rfl
          · rw [op_free hn53 hm54 hm60 hm68]
            show v0 = (op (op (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1)
            have hn75 : ¬ c1 (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1 := by
              intro h
              obtain ⟨p1297, p1298, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c2 (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1 := by
              intro h
              obtain ⟨p1299, p1300, p1301, p1302, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn77 : ¬ c3 (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1 := by
              intro h
              obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c4 (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1 := by
              intro h
              obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn75 hn76 hn77 hn78]
            show v0 = (op (node (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1)
            have hn79 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1 := by
              intro h
              obtain ⟨p1310, p1311, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1 := by
              intro h
              obtain ⟨p1312, p1313, p1314, p1315, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1 := by
              intro h
              obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy82 : c4 (node (node v1 (node (node v0 v0) (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164)))))) v1) v1 := c4_intro v1 v0 (node p1163 (node p1162 (node (node (node (node p1163 p1163) p1164) (node (node p1162 p1162) p1165)) (node (node p1163 p1163) p1164))))
            rw [op_c4 hn79 hn80 hn81 hy82]
            show v0 = v0
            rfl
    · by_cases hm83 : c3 v2 v3
      · obtain ⟨p1323, p1324, p1325, p1326, ea83, eb83⟩ := c3_elim hm83
        have e83_0 : (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) = v2 := by grind
        subst e83_0
        have e83_1 : (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))) = v3 := by grind
        subst e83_1
        rw [op_c3 hm5 hm44 hm83]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1)
        have hn84 : ¬ c1 p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) := by
          intro h
          obtain ⟨p1337, p1338, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) := by
          intro h
          obtain ⟨p1339, p1340, p1341, p1342, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c3 p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c4 p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) := by
          intro h
          obtain ⟨p1347, p1348, p1349, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn84 hn85 hn86 hn87]
        show v0 = (op (op (op v1 (op (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1)
        have hn88 : ¬ c1 (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) := by
          intro h
          obtain ⟨p1350, p1351, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c2 (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c3 (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c4 (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) := by
          intro h
          obtain ⟨p1360, p1361, p1362, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn88 hn89 hn90 hn91]
        show v0 = (op (op (op v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1)
        have hn92 : ¬ c1 v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) := by
          intro h
          obtain ⟨p1363, p1364, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm93 : c2 v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))
        · obtain ⟨p1365, p1366, p1367, p1368, ea93, eb93⟩ := c2_elim hm93
          have e93_0 : (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) = v0 := by grind
          subst e93_0
          have e93_1 : (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) = v1 := by grind
          subst e93_1
          have e93_2 : (node p1365 p1365) = p1325 := by grind
          subst e93_2
          have e93_3 : p1365 = p1366 := by grind
          subst e93_3
          have e93_4 : (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) = p1367 := by grind
          subst e93_4
          have e93_5 : (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))) = p1368 := by grind
          subst e93_5
          rw [op_c2 hn92 hm93]
          show (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) = (op (op p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))))
          have hn94 : ¬ c1 p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
            intro h
            obtain ⟨p1379, p1380, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn95 : ¬ c2 p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
            intro h
            obtain ⟨p1381, p1382, p1383, p1384, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c3 p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
            intro h
            obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c4 p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
            intro h
            obtain ⟨p1389, p1390, p1391, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn94 hn95 hn96 hn97]
          show (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) = (op (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))))
          have hy98 : c1 (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node p1365 (node (node (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := c1_intro p1365 (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))
          rw [op_c1 hy98]
          show (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) = (node (node p1365 p1365) (node p1323 (node p1324 (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))
          rfl
        · by_cases hm99 : c3 v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))
          · obtain ⟨p1394, p1395, p1396, p1397, ea99, eb99⟩ := c3_elim hm99
            have e99_0 : (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) = v1 := by grind
            subst e99_0
            have e99_1 : (node p1394 p1394) = p1323 := by grind
            subst e99_1
            have e99_2 : (node (node v0 v0) (node v0 v0)) = p1324 := by grind
            subst e99_2
            have e99_3 : (node p1396 p1396) = p1325 := by grind
            subst e99_3
            have e99_4 : (node v0 v0) = p1395 := by grind
            subst e99_4
            have e99_5 : (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))) = p1397 := by grind
            subst e99_5
            rw [op_c3 hn92 hm93 hm99]
            show v0 = (op (op p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))))))) (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))))
            have hn100 : ¬ c1 p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1412, p1413, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c2 p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1414, p1415, p1416, p1417, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c3 p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1418, p1419, p1420, p1421, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c4 p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1422, p1423, p1424, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn100 hn101 hn102 hn103]
            show v0 = (op (node p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))))))) (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))))
            have hn104 : ¬ c1 (node p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))))))) (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1425, p1426, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c2 (node p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))))))) (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := by
              intro h
              obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy106 : c3 (node p1396 (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))))))) (node p1394 (node (node v0 v0) (node (node p1396 p1396) (node (node p1394 p1394) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326)))))))) := c3_intro p1396 p1394 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node p1396 p1396) (node p1396 p1396)) (node (node (node p1394 p1394) (node p1394 p1394)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1326))))
            rw [op_c3 hn104 hn105 hy106]
            show v0 = v0
            rfl
          · by_cases hm107 : c4 v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))
            · obtain ⟨p1435, p1436, p1437, ea107, eb107⟩ := c4_elim hm107
              have e107_0 : (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) = v1 := by grind
              subst e107_0
              have e107_1 : (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) = p1435 := by grind
              subst e107_1
              rw [op_c4 hn92 hm93 hm99 hm107]
              show v0 = (op (op p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))))
              have hn108 : ¬ c1 p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
                intro h
                obtain ⟨p1455, p1456, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn109 : ¬ c2 p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
                intro h
                obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn110 : ¬ c3 p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
                intro h
                obtain ⟨p1461, p1462, p1463, p1464, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c4 p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
                intro h
                obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn108 hn109 hn110 hn111]
              show v0 = (op (node p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))))
              have hn112 : ¬ c1 (node p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := by
                intro h
                obtain ⟨p1468, p1469, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy113 : c2 (node p1436 (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))))) (node (node (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))) (node (node p1436 p1436) p1437)) (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) := c2_intro p1436 v0 (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))) p1437
              rw [op_c2 hn112 hy113]
              show v0 = v0
              rfl
            · rw [op_free hn92 hm93 hm99 hm107]
              show v0 = (op (op (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1)
              have hn114 : ¬ c1 (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1 := by
                intro h
                obtain ⟨p1474, p1475, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c2 (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1 := by
                intro h
                obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn116 : ¬ c3 (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1 := by
                intro h
                obtain ⟨p1480, p1481, p1482, p1483, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn117 : ¬ c4 (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1 := by
                intro h
                obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn114 hn115 hn116 hn117]
              show v0 = (op (node (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1)
              have hn118 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1 := by
                intro h
                obtain ⟨p1487, p1488, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn119 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1 := by
                intro h
                obtain ⟨p1489, p1490, p1491, p1492, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn120 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1 := by
                intro h
                obtain ⟨p1493, p1494, p1495, p1496, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy121 : c4 (node (node v1 (node (node v0 v0) (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326)))))))) v1) v1 := c4_intro v1 v0 (node p1325 (node p1323 (node p1324 (node (node p1325 p1325) (node (node p1323 p1323) (node (node p1324 p1324) p1326))))))
              rw [op_c4 hn118 hn119 hn120 hy121]
              show v0 = v0
              rfl
      · by_cases hm122 : c4 v2 v3
        · obtain ⟨p1500, p1501, p1502, ea122, eb122⟩ := c4_elim hm122
          have e122_0 : (node (node v3 (node (node p1501 p1501) p1502)) v3) = v2 := by grind
          subst e122_0
          have e122_1 : v3 = p1500 := by grind
          subst e122_1
          rw [op_c4 hm5 hm44 hm83 hm122]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1)
          have hn123 : ¬ c1 p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3) := by
            intro h
            obtain ⟨p1516, p1517, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3) := by
            intro h
            obtain ⟨p1518, p1519, p1520, p1521, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3) := by
            intro h
            obtain ⟨p1522, p1523, p1524, p1525, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3) := by
            intro h
            obtain ⟨p1526, p1527, p1528, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126]
          show v0 = (op (op (op v1 (op (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1)
          have hn127 : ¬ c1 (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)) := by
            intro h
            obtain ⟨p1529, p1530, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)) := by
            intro h
            obtain ⟨p1531, p1532, p1533, p1534, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)) := by
            intro h
            obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)) := by
            intro h
            obtain ⟨p1539, p1540, p1541, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130]
          show v0 = (op (op (op v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1)
          have hn131 : ¬ c1 v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) := by
            intro h
            obtain ⟨p1542, p1543, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm132 : c2 v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))
          · obtain ⟨p1544, p1545, p1546, p1547, ea132, eb132⟩ := c2_elim hm132
            have e132_0 : (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) = v0 := by grind
            subst e132_0
            have e132_1 : (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) = v1 := by grind
            subst e132_1
            have e132_2 : (node p1544 p1544) = p1501 := by grind
            subst e132_2
            have e132_3 : p1544 = p1545 := by grind
            subst e132_3
            have e132_4 : (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3) = p1546 := by grind
            subst e132_4
            have e132_5 : (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3) = p1547 := by grind
            subst e132_5
            rw [op_c2 hn131 hm132]
            show (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) = (op (op p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))))) (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))))
            have hn133 : ¬ c1 p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) := by
              intro h
              obtain ⟨p1562, p1563, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn134 : ¬ c2 p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) := by
              intro h
              obtain ⟨p1564, p1565, p1566, p1567, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c3 p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) := by
              intro h
              obtain ⟨p1568, p1569, p1570, p1571, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c4 p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) := by
              intro h
              obtain ⟨p1572, p1573, p1574, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn133 hn134 hn135 hn136]
            show (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) = (op (node p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))))) (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))))
            have hy137 : c1 (node p1544 (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))))) (node p1544 (node (node (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))) (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)))) := c1_intro p1544 (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)
            rw [op_c1 hy137]
            show (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3)) = (node (node p1544 p1544) (node (node v3 (node (node (node p1544 p1544) (node p1544 p1544)) p1502)) v3))
            rfl
          · by_cases hm138 : c3 v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))
            · obtain ⟨p1577, p1578, p1579, p1580, ea138, eb138⟩ := c3_elim hm138
              have e138_0 : (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) = v1 := by grind
              subst e138_0
              have e138_1 : (node (node (node v0 v0) (node v0 v0)) p1580) = v3 := by grind
              subst e138_1
              have e138_2 : (node v0 v0) = p1501 := by grind
              subst e138_2
              have e138_3 : p1580 = p1502 := by grind
              subst e138_3
              have e138_4 : (node (node (node v0 v0) (node v0 v0)) p1580) = p1577 := by grind
              subst e138_4
              have e138_5 : (node v0 v0) = p1578 := by grind
              subst e138_5
              have e138_6 : v0 = p1579 := by grind
              subst e138_6
              rw [op_c3 hn131 hm132 hm138]
              show v0 = (op (op v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580)))))) (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))))
              have hn139 : ¬ c1 v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1599, p1600, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn140 : ¬ c2 v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1601, p1602, p1603, p1604, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn141 : ¬ c3 v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1605, p1606, p1607, p1608, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c4 v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1609, p1610, p1611, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn139 hn140 hn141 hn142]
              show v0 = (op (node v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580)))))) (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))))
              have hn143 : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580)))))) (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1612, p1613, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c2 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580)))))) (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := by
                intro h
                obtain ⟨p1614, p1615, p1616, p1617, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy145 : c3 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580)))))) (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1580) (node (node (node v0 v0) (node v0 v0)) p1580)) (node (node (node v0 v0) (node v0 v0)) p1580))))) := c3_intro v0 (node (node (node v0 v0) (node v0 v0)) p1580) v0 (node (node (node v0 v0) (node v0 v0)) p1580)
              rw [op_c3 hn143 hn144 hy145]
              show v0 = v0
              rfl
            · by_cases hm146 : c4 v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))
              · obtain ⟨p1622, p1623, p1624, ea146, eb146⟩ := c4_elim hm146
                have e146_0 : (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) = v1 := by grind
                subst e146_0
                have e146_1 : (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) = p1622 := by grind
                subst e146_1
                rw [op_c4 hn131 hm132 hm138 hm146]
                show v0 = (op (op p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))))) (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))))
                have hn147 : ¬ c1 p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := by
                  intro h
                  obtain ⟨p1646, p1647, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn148 : ¬ c2 p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := by
                  intro h
                  obtain ⟨p1648, p1649, p1650, p1651, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn149 : ¬ c3 p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := by
                  intro h
                  obtain ⟨p1652, p1653, p1654, p1655, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn150 : ¬ c4 p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := by
                  intro h
                  obtain ⟨p1656, p1657, p1658, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn147 hn148 hn149 hn150]
                show v0 = (op (node p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))))) (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))))
                have hn151 : ¬ c1 (node p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))))) (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := by
                  intro h
                  obtain ⟨p1659, p1660, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy152 : c2 (node p1623 (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))))) (node (node (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))) (node (node p1623 p1623) p1624)) (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) := c2_intro p1623 v0 (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)) p1624
                rw [op_c2 hn151 hy152]
                show v0 = v0
                rfl
              · rw [op_free hn131 hm132 hm138 hm146]
                show v0 = (op (op (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1)
                have hn153 : ¬ c1 (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1 := by
                  intro h
                  obtain ⟨p1665, p1666, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn154 : ¬ c2 (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1 := by
                  intro h
                  obtain ⟨p1667, p1668, p1669, p1670, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn155 : ¬ c3 (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1 := by
                  intro h
                  obtain ⟨p1671, p1672, p1673, p1674, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn156 : ¬ c4 (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1 := by
                  intro h
                  obtain ⟨p1675, p1676, p1677, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn153 hn154 hn155 hn156]
                show v0 = (op (node (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1)
                have hn157 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1 := by
                  intro h
                  obtain ⟨p1678, p1679, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn158 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1 := by
                  intro h
                  obtain ⟨p1680, p1681, p1682, p1683, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn159 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1 := by
                  intro h
                  obtain ⟨p1684, p1685, p1686, p1687, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy160 : c4 (node (node v1 (node (node v0 v0) (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3)))) v1) v1 := c4_intro v1 v0 (node p1501 (node (node v3 (node (node p1501 p1501) p1502)) v3))
                rw [op_c4 hn157 hn158 hn159 hy160]
                show v0 = v0
                rfl
        · rw [op_free hm5 hm44 hm83 hm122]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) v2))) v1) v1)
          have hn161 : ¬ c1 (node v2 v3) v2 := by
            intro h
            obtain ⟨p1691, p1692, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c2 (node v2 v3) v2 := by
            intro h
            obtain ⟨p1693, p1694, p1695, p1696, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c3 (node v2 v3) v2 := by
            intro h
            obtain ⟨p1697, p1698, p1699, p1700, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c4 (node v2 v3) v2 := by
            intro h
            obtain ⟨p1701, p1702, p1703, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn161 hn162 hn163 hn164]
          show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 v3) v2))) v1) v1)
          have hn165 : ¬ c1 (node v0 v0) (node (node v2 v3) v2) := by
            intro h
            obtain ⟨p1704, p1705, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn166 : ¬ c2 (node v0 v0) (node (node v2 v3) v2) := by
            intro h
            obtain ⟨p1706, p1707, p1708, p1709, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn167 : ¬ c3 (node v0 v0) (node (node v2 v3) v2) := by
            intro h
            obtain ⟨p1710, p1711, p1712, p1713, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn168 : ¬ c4 (node v0 v0) (node (node v2 v3) v2) := by
            intro h
            obtain ⟨p1714, p1715, p1716, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn165 hn166 hn167 hn168]
          show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1)
          by_cases hm169 : c1 v1 (node (node v0 v0) (node (node v2 v3) v2))
          · obtain ⟨p1717, p1718, ea169, eb169⟩ := c1_elim hm169
            have e169_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) = v1 := by grind
            subst e169_0
            have e169_1 : (node (node (node v0 v0) (node v0 v0)) p1718) = v2 := by grind
            subst e169_1
            have e169_2 : (node (node (node v0 v0) (node v0 v0)) p1718) = v3 := by grind
            subst e169_2
            have e169_3 : (node v0 v0) = p1717 := by grind
            subst e169_3
            rw [op_c1 hm169]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))))
            have hn170 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1734, p1735, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1736, p1737, p1738, p1739, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn172 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1740, p1741, p1742, p1743, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1744, p1745, p1746, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn170 hn171 hn172 hn173]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))))
            have hn174 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1747, p1748, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := by
              intro h
              obtain ⟨p1749, p1750, p1751, p1752, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy176 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1718) (node (node (node v0 v0) (node v0 v0)) p1718)) (node (node (node v0 v0) (node v0 v0)) p1718)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1718) (node v0 v0) v0 p1718
            rw [op_c3 hn174 hn175 hy176]
            show v0 = v0
            rfl
          · by_cases hm177 : c2 v1 (node (node v0 v0) (node (node v2 v3) v2))
            · obtain ⟨p1757, p1758, p1759, p1760, ea177, eb177⟩ := c2_elim hm177
              have e177_0 : (node (node p1757 p1757) p1757) = v0 := by grind
              subst e177_0
              have e177_1 : (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) = v1 := by grind
              subst e177_1
              have e177_2 : p1757 = v2 := by grind
              subst e177_2
              have e177_3 : p1757 = v3 := by grind
              subst e177_3
              have e177_4 : p1757 = p1758 := by grind
              subst e177_4
              have e177_5 : p1757 = p1759 := by grind
              subst e177_5
              have e177_6 : p1757 = p1760 := by grind
              subst e177_6
              rw [op_c2 hm169 hm177]
              show (node (node p1757 p1757) p1757) = (op (op p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757)))) (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))))
              have hn178 : ¬ c1 p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) := by
                intro h
                obtain ⟨p1780, p1781, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn179 : ¬ c2 p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) := by
                intro h
                obtain ⟨p1782, p1783, p1784, p1785, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn180 : ¬ c3 p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) := by
                intro h
                obtain ⟨p1786, p1787, p1788, p1789, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn181 : ¬ c4 p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) := by
                intro h
                obtain ⟨p1790, p1791, p1792, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn178 hn179 hn180 hn181]
              show (node (node p1757 p1757) p1757) = (op (node p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757)))) (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))))
              have hy182 : c1 (node p1757 (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757)))) (node p1757 (node (node (node (node p1757 p1757) p1757) (node (node p1757 p1757) p1757)) (node (node p1757 p1757) p1757))) := c1_intro p1757 p1757
              rw [op_c1 hy182]
              show (node (node p1757 p1757) p1757) = (node (node p1757 p1757) p1757)
              rfl
            · by_cases hm183 : c3 v1 (node (node v0 v0) (node (node v2 v3) v2))
              · obtain ⟨p1795, p1796, p1797, p1798, ea183, eb183⟩ := c3_elim hm183
                have e183_0 : (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) = v1 := by grind
                subst e183_0
                have e183_1 : (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) = v2 := by grind
                subst e183_1
                have e183_2 : (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) = v3 := by grind
                subst e183_2
                have e183_3 : (node v0 v0) = p1796 := by grind
                subst e183_3
                have e183_4 : (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) = p1797 := by grind
                subst e183_4
                rw [op_c3 hm169 hm177 hm183]
                show v0 = (op (op (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)))))) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))))
                have hn184 : ¬ c1 (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1822, p1823, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn185 : ¬ c2 (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1824, p1825, p1826, p1827, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn186 : ¬ c3 (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1828, p1829, p1830, p1831, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn187 : ¬ c4 (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1832, p1833, p1834, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn184 hn185 hn186 hn187]
                show v0 = (op (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)))))) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))))
                have hn188 : ¬ c1 (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)))))) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1835, p1836, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn189 : ¬ c2 (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)))))) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := by
                  intro h
                  obtain ⟨p1837, p1838, p1839, p1840, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy190 : c3 (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)))))) (node p1795 (node (node v0 v0) (node (node (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))) (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798))))) := c3_intro (node (node p1795 p1795) (node (node (node v0 v0) (node v0 v0)) p1798)) p1795 v0 (node (node (node v0 v0) (node v0 v0)) p1798)
                rw [op_c3 hn188 hn189 hy190]
                show v0 = v0
                rfl
              · by_cases hm191 : c4 v1 (node (node v0 v0) (node (node v2 v3) v2))
                · obtain ⟨p1845, p1846, p1847, ea191, eb191⟩ := c4_elim hm191
                  have e191_0 : (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) = v1 := by grind
                  subst e191_0
                  have e191_1 : (node (node v0 v0) (node (node v2 v3) v2)) = p1845 := by grind
                  subst e191_1
                  rw [op_c4 hm169 hm177 hm183 hm191]
                  show v0 = (op (op p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2)))) (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))))
                  have hn192 : ¬ c1 p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := by
                    intro h
                    obtain ⟨p1874, p1875, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn193 : ¬ c2 p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := by
                    intro h
                    obtain ⟨p1876, p1877, p1878, p1879, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn194 : ¬ c3 p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := by
                    intro h
                    obtain ⟨p1880, p1881, p1882, p1883, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn195 : ¬ c4 p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := by
                    intro h
                    obtain ⟨p1884, p1885, p1886, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn192 hn193 hn194 hn195]
                  show v0 = (op (node p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2)))) (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))))
                  have hn196 : ¬ c1 (node p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2)))) (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := by
                    intro h
                    obtain ⟨p1887, p1888, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy197 : c2 (node p1846 (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2)))) (node (node (node (node v0 v0) (node (node v2 v3) v2)) (node (node p1846 p1846) p1847)) (node (node v0 v0) (node (node v2 v3) v2))) := c2_intro p1846 v0 (node (node v2 v3) v2) p1847
                  rw [op_c2 hn196 hy197]
                  show v0 = v0
                  rfl
                · rw [op_free hm169 hm177 hm183 hm191]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1)
                  have hn198 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1 := by
                    intro h
                    obtain ⟨p1893, p1894, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn199 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1 := by
                    intro h
                    obtain ⟨p1895, p1896, p1897, p1898, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn200 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1 := by
                    intro h
                    obtain ⟨p1899, p1900, p1901, p1902, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn201 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1 := by
                    intro h
                    obtain ⟨p1903, p1904, p1905, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn198 hn199 hn200 hn201]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1)
                  have hn202 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1 := by
                    intro h
                    obtain ⟨p1906, p1907, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn203 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1 := by
                    intro h
                    obtain ⟨p1908, p1909, p1910, p1911, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn204 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1 := by
                    intro h
                    obtain ⟨p1912, p1913, p1914, p1915, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy205 : c4 (node (node v1 (node (node v0 v0) (node (node v2 v3) v2))) v1) v1 := c4_intro v1 v0 (node (node v2 v3) v2)
                  rw [op_c4 hn202 hn203 hn204 hy205]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Af309262eb2

#print axioms MDLab.TermModel.Af309262eb2.law
