/-!
# A term model for  x = ((y*((x*x)*((z*w)*(z*x))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aa987aefdc4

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) (op v2 v0)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 v3) (op v2 v0)))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v3 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 p1013) p1014) (op (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
    by_cases hm6 : c1 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0
    · obtain ⟨p1017, p1018, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v0 := by grind
      subst e6_0
      have e6_1 : p1013 = p1017 := by grind
      subst e6_1
      have e6_2 : p1014 = p1018 := by grind
      subst e6_2
      rw [op_c1 hm6]
      show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (op (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1)
      have hn7 : ¬ c1 (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014) := by
        intro h
        obtain ⟨p1021, p1022, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014) := by
        intro h
        obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014) := by
        intro h
        obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014) := by
        intro h
        obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1)
      have hn11 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) := by
        intro h
        obtain ⟨p1034, p1035, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) := by
        intro h
        obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) := by
        intro h
        obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (op v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1)
      have hn15 : ¬ c1 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c3 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) := by
        intro h
        obtain ⟨p1053, p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm18 : c4 v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))
      · obtain ⟨p1057, p1058, p1059, ea18, eb18⟩ := c4_elim hm18
        have e18_0 : (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) = v1 := by grind
        subst e18_0
        have e18_1 : (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) = p1057 := by grind
        subst e18_1
        rw [op_c4 hn15 hn16 hn17 hm18]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))))) (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))))
        have hn19 : ¬ c1 p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := by
          intro h
          obtain ⟨p1063, p1064, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn20 : ¬ c2 p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := by
          intro h
          obtain ⟨p1065, p1066, p1067, p1068, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c3 p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := by
          intro h
          obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn22 : ¬ c4 p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn19 hn20 hn21 hn22]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (node p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))))) (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))))
        have hn23 : ¬ c1 (node p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))))) (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := by
          intro h
          obtain ⟨p1076, p1077, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy24 : c2 (node p1058 (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))))) (node (node (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))) (node (node p1058 p1058) p1059)) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) := c2_intro p1058 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) p1059
        rw [op_c2 hn23 hy24]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))
        rfl
      · rw [op_free hn15 hn16 hn17 hm18]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (op (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1)
        have hn25 : ¬ c1 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1 := by
          intro h
          obtain ⟨p1082, p1083, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c2 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1 := by
          intro h
          obtain ⟨p1084, p1085, p1086, p1087, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c3 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1 := by
          intro h
          obtain ⟨p1088, p1089, p1090, p1091, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c4 (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1 := by
          intro h
          obtain ⟨p1092, p1093, p1094, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn25 hn26 hn27 hn28]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (op (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1)
        have hn29 : ¬ c1 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1 := by
          intro h
          obtain ⟨p1095, p1096, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c2 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1 := by
          intro h
          obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c3 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1 := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy32 : c4 (node (node v1 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)))) v1) v1 := c4_intro v1 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014))
        rw [op_c4 hn29 hn30 hn31 hy32]
        show (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))
        rfl
    · have hn33 : ¬ c2 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0 := by
        intro h
        obtain ⟨p1108, p1109, p1110, p1111, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0 := by
        intro h
        obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro p1013 (node (node p1013 p1013) p1115)
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn35 : ¬ c4 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0 := by
        intro h
        obtain ⟨p1118, p1119, p1120, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm6 hn33 hn34 hn35]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
      have hn36 : ¬ c1 (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0) := by
        intro h
        obtain ⟨p1121, p1122, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn37 : ¬ c2 (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0) := by
        intro h
        obtain ⟨p1123, p1124, p1125, p1126, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn38 : ¬ c3 (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0) := by
        intro h
        obtain ⟨p1127, p1128, p1129, p1130, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c4 (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0) := by
        intro h
        obtain ⟨p1131, p1132, p1133, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn36 hn37 hn38 hn39]
      show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
      have hn40 : ¬ c1 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)) := by
        intro h
        obtain ⟨p1134, p1135, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c2 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)) := by
        intro h
        obtain ⟨p1136, p1137, p1138, p1139, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c3 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)) := by
        intro h
        obtain ⟨p1140, p1141, p1142, p1143, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c4 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)) := by
        intro h
        obtain ⟨p1144, p1145, p1146, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn40 hn41 hn42 hn43]
      show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
      have hn44 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) := by
        intro h
        obtain ⟨p1147, p1148, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) := by
        intro h
        obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) := by
        intro h
        obtain ⟨p1153, p1154, p1155, p1156, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm47 : c4 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))
      · obtain ⟨p1157, p1158, p1159, ea47, eb47⟩ := c4_elim hm47
        have e47_0 : (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) = v1 := by grind
        subst e47_0
        have e47_1 : (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) = p1157 := by grind
        subst e47_1
        rw [op_c4 hn44 hn45 hn46 hm47]
        show v0 = (op (op p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))))
        have hn48 : ¬ c1 p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := by
          intro h
          obtain ⟨p1165, p1166, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c2 p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := by
          intro h
          obtain ⟨p1167, p1168, p1169, p1170, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn50 : ¬ c3 p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := by
          intro h
          obtain ⟨p1171, p1172, p1173, p1174, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c4 p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := by
          intro h
          obtain ⟨p1175, p1176, p1177, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn48 hn49 hn50 hn51]
        show v0 = (op (node p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))))
        have hn52 : ¬ c1 (node p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := by
          intro h
          obtain ⟨p1178, p1179, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy53 : c2 (node p1158 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))) (node (node p1158 p1158) p1159)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) := c2_intro p1158 v0 (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)) p1159
        rw [op_c2 hn52 hy53]
        show v0 = v0
        rfl
      · rw [op_free hn44 hn45 hn46 hm47]
        show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
        have hn54 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1 := by
          intro h
          obtain ⟨p1184, p1185, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1 := by
          intro h
          obtain ⟨p1186, p1187, p1188, p1189, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1 := by
          intro h
          obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1 := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn54 hn55 hn56 hn57]
        show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1)
        have hn58 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1 := by
          intro h
          obtain ⟨p1197, p1198, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1 := by
          intro h
          obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1 := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy61 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0)))) v1) v1 := c4_intro v1 v0 (node (node (node p1013 p1013) p1014) (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) v0))
        rw [op_c4 hn58 hn59 hn60 hy61]
        show v0 = v0
        rfl
  · by_cases hm62 : c2 v2 v3
    · obtain ⟨p1210, p1211, p1212, p1213, ea62, eb62⟩ := c2_elim hm62
      have e62_0 : (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = v2 := by grind
      subst e62_0
      have e62_1 : (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = v3 := by grind
      subst e62_1
      rw [op_c2 hm5 hm62]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1211 (op (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
      have hn63 : ¬ c1 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0 := by
        intro h
        obtain ⟨p1220, p1221, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm64 : c2 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0
      · obtain ⟨p1222, p1223, p1224, p1225, ea64, eb64⟩ := c2_elim hm64
        have e64_0 : (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = v0 := by grind
        subst e64_0
        have e64_1 : p1210 = p1222 := by grind
        subst e64_1
        have e64_2 : p1211 = p1223 := by grind
        subst e64_2
        have e64_3 : p1212 = p1224 := by grind
        subst e64_3
        have e64_4 : p1213 = p1225 := by grind
        subst e64_4
        rw [op_c2 hn63 hm64]
        show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (op (op v1 (op (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (op p1211 p1211))) v1) v1)
        have hn65 : ¬ c1 p1211 p1211 := by
          intro h
          obtain ⟨p1232, p1233, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c2 p1211 p1211 := by
          intro h
          obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c3 p1211 p1211 := by
          intro h
          obtain ⟨p1238, p1239, p1240, p1241, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c4 p1211 p1211 := by
          intro h
          obtain ⟨p1242, p1243, p1244, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn65 hn66 hn67 hn68]
        show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (op (op v1 (op (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1)
        have hn69 : ¬ c1 (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211) := by
          intro h
          obtain ⟨p1245, p1246, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c2 (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211) := by
          intro h
          obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c3 (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211) := by
          intro h
          obtain ⟨p1251, p1252, p1253, p1254, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c4 (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211) := by
          intro h
          obtain ⟨p1255, p1256, p1257, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn69 hn70 hn71 hn72]
        show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (op (op v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1)
        have hn73 : ¬ c1 v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) := by
          intro h
          obtain ⟨p1258, p1259, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c2 v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) := by
          intro h
          obtain ⟨p1260, p1261, p1262, p1263, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c3 v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) := by
          intro h
          obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm76 : c4 v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))
        · obtain ⟨p1268, p1269, p1270, ea76, eb76⟩ := c4_elim hm76
          have e76_0 : (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) = v1 := by grind
          subst e76_0
          have e76_1 : (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) = p1268 := by grind
          subst e76_1
          rw [op_c4 hn73 hn74 hn75 hm76]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (op p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)))) (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))))
          have hn77 : ¬ c1 p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := by
            intro h
            obtain ⟨p1276, p1277, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn78 : ¬ c2 p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := by
            intro h
            obtain ⟨p1278, p1279, p1280, p1281, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn79 : ¬ c3 p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := by
            intro h
            obtain ⟨p1282, p1283, p1284, p1285, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn80 : ¬ c4 p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := by
            intro h
            obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn77 hn78 hn79 hn80]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (node p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)))) (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))))
          have hn81 : ¬ c1 (node p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)))) (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := by
            intro h
            obtain ⟨p1289, p1290, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy82 : c2 (node p1269 (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)))) (node (node (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211)) (node (node p1269 p1269) p1270)) (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) := c2_intro p1269 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node p1211 p1211) p1270
          rw [op_c2 hn81 hy82]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))
          rfl
        · rw [op_free hn73 hn74 hn75 hm76]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (op (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1)
          have hn83 : ¬ c1 (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1 := by
            intro h
            obtain ⟨p1295, p1296, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn84 : ¬ c2 (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1 := by
            intro h
            obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c3 (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1 := by
            intro h
            obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c4 (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1 := by
            intro h
            obtain ⟨p1305, p1306, p1307, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn83 hn84 hn85 hn86]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (op (node (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1)
          have hn87 : ¬ c1 (node (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1 := by
            intro h
            obtain ⟨p1308, p1309, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 (node (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1 := by
            intro h
            obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c3 (node (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1 := by
            intro h
            obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy90 : c4 (node (node v1 (node (node (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1211 p1211))) v1) v1 := c4_intro v1 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) (node p1211 p1211)
          rw [op_c4 hn87 hn88 hn89 hy90]
          show (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))
          rfl
      · have hn91 : ¬ c3 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0 := by
          intro h
          obtain ⟨p1321, p1322, p1323, p1324, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c4 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0 := by
          intro h
          obtain ⟨p1325, p1326, p1327, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn63 hm64 hn91 hn92]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
        have hn93 : ¬ c1 p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0) := by
          intro h
          obtain ⟨p1328, p1329, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c2 p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0) := by
          intro h
          obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c3 p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0) := by
          intro h
          obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn96 : ¬ c4 p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0) := by
          intro h
          obtain ⟨p1338, p1339, p1340, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn93 hn94 hn95 hn96]
        show v0 = (op (op (op v1 (op (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
        have hn97 : ¬ c1 (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)) := by
          intro h
          obtain ⟨p1341, p1342, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c2 (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c3 (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)) := by
          intro h
          obtain ⟨p1347, p1348, p1349, p1350, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c4 (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)) := by
          intro h
          obtain ⟨p1351, p1352, p1353, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn97 hn98 hn99 hn100]
        show v0 = (op (op (op v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
        have hn101 : ¬ c1 v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) := by
          intro h
          obtain ⟨p1354, p1355, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c2 v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c3 v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) := by
          intro h
          obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm104 : c4 v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))
        · obtain ⟨p1364, p1365, p1366, ea104, eb104⟩ := c4_elim hm104
          have e104_0 : (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) = v1 := by grind
          subst e104_0
          have e104_1 : (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) = p1364 := by grind
          subst e104_1
          rw [op_c4 hn101 hn102 hn103 hm104]
          show v0 = (op (op p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))))) (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))))
          have hn105 : ¬ c1 p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := by
            intro h
            obtain ⟨p1376, p1377, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c2 p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := by
            intro h
            obtain ⟨p1378, p1379, p1380, p1381, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c3 p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := by
            intro h
            obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c4 p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := by
            intro h
            obtain ⟨p1386, p1387, p1388, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn105 hn106 hn107 hn108]
          show v0 = (op (node p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))))) (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))))
          have hn109 : ¬ c1 (node p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))))) (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := by
            intro h
            obtain ⟨p1389, p1390, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy110 : c2 (node p1365 (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))))) (node (node (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))) (node (node p1365 p1365) p1366)) (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) := c2_intro p1365 v0 (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)) p1366
          rw [op_c2 hn109 hy110]
          show v0 = v0
          rfl
        · rw [op_free hn101 hn102 hn103 hm104]
          show v0 = (op (op (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
          have hn111 : ¬ c1 (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1 := by
            intro h
            obtain ⟨p1395, p1396, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1 := by
            intro h
            obtain ⟨p1397, p1398, p1399, p1400, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1 := by
            intro h
            obtain ⟨p1401, p1402, p1403, p1404, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1 := by
            intro h
            obtain ⟨p1405, p1406, p1407, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114]
          show v0 = (op (node (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1)
          have hn115 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1 := by
            intro h
            obtain ⟨p1408, p1409, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1 := by
            intro h
            obtain ⟨p1410, p1411, p1412, p1413, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1 := by
            intro h
            obtain ⟨p1414, p1415, p1416, p1417, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy118 : c4 (node (node v1 (node (node v0 v0) (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0)))) v1) v1 := c4_intro v1 v0 (node p1211 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) v0))
          rw [op_c4 hn115 hn116 hn117 hy118]
          show v0 = v0
          rfl
    · by_cases hm119 : c3 v2 v3
      · obtain ⟨p1421, p1422, p1423, p1424, ea119, eb119⟩ := c3_elim hm119
        have e119_0 : (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) = v2 := by grind
        subst e119_0
        have e119_1 : (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = v3 := by grind
        subst e119_1
        rw [op_c3 hm5 hm62 hm119]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1423 (op (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
        have hn120 : ¬ c1 (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0 := by
          intro h
          obtain ⟨p1435, p1436, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro p1422 (node (node p1422 p1422) p1424)
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn121 : ¬ c2 (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0 := by
          intro h
          obtain ⟨p1439, p1440, p1441, p1442, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm122 : c3 (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0
        · obtain ⟨p1443, p1444, p1445, p1446, ea122, eb122⟩ := c3_elim hm122
          have e122_0 : (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = v0 := by grind
          subst e122_0
          have e122_1 : p1421 = p1443 := by grind
          subst e122_1
          have e122_2 : p1422 = p1444 := by grind
          subst e122_2
          have e122_3 : p1423 = p1445 := by grind
          subst e122_3
          have e122_4 : p1424 = p1446 := by grind
          subst e122_4
          rw [op_c3 hn120 hn121 hm122]
          show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (op (op v1 (op (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (op p1423 p1423))) v1) v1)
          have hn123 : ¬ c1 p1423 p1423 := by
            intro h
            obtain ⟨p1457, p1458, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 p1423 p1423 := by
            intro h
            obtain ⟨p1459, p1460, p1461, p1462, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 p1423 p1423 := by
            intro h
            obtain ⟨p1463, p1464, p1465, p1466, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 p1423 p1423 := by
            intro h
            obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126]
          show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (op (op v1 (op (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1)
          have hn127 : ¬ c1 (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423) := by
            intro h
            obtain ⟨p1470, p1471, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423) := by
            intro h
            obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423) := by
            intro h
            obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423) := by
            intro h
            obtain ⟨p1480, p1481, p1482, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130]
          show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (op (op v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1)
          have hn131 : ¬ c1 v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) := by
            intro h
            obtain ⟨p1483, p1484, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) := by
            intro h
            obtain ⟨p1485, p1486, p1487, p1488, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) := by
            intro h
            obtain ⟨p1489, p1490, p1491, p1492, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm134 : c4 v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))
          · obtain ⟨p1493, p1494, p1495, ea134, eb134⟩ := c4_elim hm134
            have e134_0 : (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) = v1 := by grind
            subst e134_0
            have e134_1 : (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) = p1493 := by grind
            subst e134_1
            rw [op_c4 hn131 hn132 hn133 hm134]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (op p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)))) (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))))
            have hn135 : ¬ c1 p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := by
              intro h
              obtain ⟨p1505, p1506, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c2 p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := by
              intro h
              obtain ⟨p1507, p1508, p1509, p1510, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c3 p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := by
              intro h
              obtain ⟨p1511, p1512, p1513, p1514, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c4 p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := by
              intro h
              obtain ⟨p1515, p1516, p1517, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn135 hn136 hn137 hn138]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (node p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)))) (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))))
            have hn139 : ¬ c1 (node p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)))) (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := by
              intro h
              obtain ⟨p1518, p1519, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy140 : c2 (node p1494 (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)))) (node (node (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423)) (node (node p1494 p1494) p1495)) (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) := c2_intro p1494 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1423 p1423) p1495
            rw [op_c2 hn139 hy140]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))
            rfl
          · rw [op_free hn131 hn132 hn133 hm134]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (op (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1)
            have hn141 : ¬ c1 (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1 := by
              intro h
              obtain ⟨p1524, p1525, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c2 (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1 := by
              intro h
              obtain ⟨p1526, p1527, p1528, p1529, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c3 (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1 := by
              intro h
              obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c4 (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1 := by
              intro h
              obtain ⟨p1534, p1535, p1536, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn141 hn142 hn143 hn144]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (op (node (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1)
            have hn145 : ¬ c1 (node (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1 := by
              intro h
              obtain ⟨p1537, p1538, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c2 (node (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1 := by
              intro h
              obtain ⟨p1539, p1540, p1541, p1542, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c3 (node (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1 := by
              intro h
              obtain ⟨p1543, p1544, p1545, p1546, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy148 : c4 (node (node v1 (node (node (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) (node p1423 p1423))) v1) v1 := c4_intro v1 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) (node p1423 p1423)
            rw [op_c4 hn145 hn146 hn147 hy148]
            show (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424)))) = (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))
            rfl
        · have hn149 : ¬ c4 (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0 := by
            intro h
            obtain ⟨p1550, p1551, p1552, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn120 hn121 hm122 hn149]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
          have hn150 : ¬ c1 p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0) := by
            intro h
            obtain ⟨p1553, p1554, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn151 : ¬ c2 p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0) := by
            intro h
            obtain ⟨p1555, p1556, p1557, p1558, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c3 p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0) := by
            intro h
            obtain ⟨p1559, p1560, p1561, p1562, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn153 : ¬ c4 p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0) := by
            intro h
            obtain ⟨p1563, p1564, p1565, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn150 hn151 hn152 hn153]
          show v0 = (op (op (op v1 (op (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
          have hn154 : ¬ c1 (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)) := by
            intro h
            obtain ⟨p1566, p1567, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c2 (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)) := by
            intro h
            obtain ⟨p1568, p1569, p1570, p1571, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c3 (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)) := by
            intro h
            obtain ⟨p1572, p1573, p1574, p1575, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn157 : ¬ c4 (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)) := by
            intro h
            obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn154 hn155 hn156 hn157]
          show v0 = (op (op (op v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
          have hn158 : ¬ c1 v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) := by
            intro h
            obtain ⟨p1579, p1580, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c2 v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) := by
            intro h
            obtain ⟨p1581, p1582, p1583, p1584, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c3 v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) := by
            intro h
            obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm161 : c4 v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))
          · obtain ⟨p1589, p1590, p1591, ea161, eb161⟩ := c4_elim hm161
            have e161_0 : (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) = v1 := by grind
            subst e161_0
            have e161_1 : (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) = p1589 := by grind
            subst e161_1
            rw [op_c4 hn158 hn159 hn160 hm161]
            show v0 = (op (op p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))))) (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))))
            have hn162 : ¬ c1 p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := by
              intro h
              obtain ⟨p1605, p1606, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c2 p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := by
              intro h
              obtain ⟨p1607, p1608, p1609, p1610, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c3 p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := by
              intro h
              obtain ⟨p1611, p1612, p1613, p1614, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c4 p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := by
              intro h
              obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn162 hn163 hn164 hn165]
            show v0 = (op (node p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))))) (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))))
            have hn166 : ¬ c1 (node p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))))) (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := by
              intro h
              obtain ⟨p1618, p1619, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy167 : c2 (node p1590 (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))))) (node (node (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))) (node (node p1590 p1590) p1591)) (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) := c2_intro p1590 v0 (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)) p1591
            rw [op_c2 hn166 hy167]
            show v0 = v0
            rfl
          · rw [op_free hn158 hn159 hn160 hm161]
            show v0 = (op (op (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
            have hn168 : ¬ c1 (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1 := by
              intro h
              obtain ⟨p1624, p1625, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1 := by
              intro h
              obtain ⟨p1626, p1627, p1628, p1629, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1 := by
              intro h
              obtain ⟨p1630, p1631, p1632, p1633, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c4 (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1 := by
              intro h
              obtain ⟨p1634, p1635, p1636, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn168 hn169 hn170 hn171]
            show v0 = (op (node (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1)
            have hn172 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1 := by
              intro h
              obtain ⟨p1637, p1638, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1 := by
              intro h
              obtain ⟨p1639, p1640, p1641, p1642, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1 := by
              intro h
              obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy175 : c4 (node (node v1 (node (node v0 v0) (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0)))) v1) v1 := c4_intro v1 v0 (node p1423 (node (node p1421 (node p1422 (node (node p1423 p1423) (node (node p1421 p1421) (node (node p1422 p1422) p1424))))) v0))
            rw [op_c4 hn172 hn173 hn174 hy175]
            show v0 = v0
            rfl
      · by_cases hm176 : c4 v2 v3
        · obtain ⟨p1650, p1651, p1652, ea176, eb176⟩ := c4_elim hm176
          have e176_0 : (node (node v3 (node (node p1651 p1651) p1652)) v3) = v2 := by grind
          subst e176_0
          have e176_1 : v3 = p1650 := by grind
          subst e176_1
          rw [op_c4 hm5 hm62 hm119 hm176]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1651 (op (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
          have hn177 : ¬ c1 (node (node v3 (node (node p1651 p1651) p1652)) v3) v0 := by
            intro h
            obtain ⟨p1666, p1667, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c2 (node (node v3 (node (node p1651 p1651) p1652)) v3) v0 := by
            intro h
            obtain ⟨p1668, p1669, p1670, p1671, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c3 (node (node v3 (node (node p1651 p1651) p1652)) v3) v0 := by
            intro h
            obtain ⟨p1672, p1673, p1674, p1675, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm180 : c4 (node (node v3 (node (node p1651 p1651) p1652)) v3) v0
          · obtain ⟨p1676, p1677, p1678, ea180, eb180⟩ := c4_elim hm180
            have e180_0 : v3 = v0 := by grind
            subst e180_0
            have e180_1 : v3 = p1676 := by grind
            subst e180_1
            have e180_2 : p1651 = p1677 := by grind
            subst e180_2
            have e180_3 : p1652 = p1678 := by grind
            subst e180_3
            rw [op_c4 hn177 hn178 hn179 hm180]
            show v3 = (op (op (op v1 (op (node v3 v3) (op p1651 p1651))) v1) v1)
            have hn181 : ¬ c1 p1651 p1651 := by
              intro h
              obtain ⟨p1692, p1693, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c2 p1651 p1651 := by
              intro h
              obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c3 p1651 p1651 := by
              intro h
              obtain ⟨p1698, p1699, p1700, p1701, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn184 : ¬ c4 p1651 p1651 := by
              intro h
              obtain ⟨p1702, p1703, p1704, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn181 hn182 hn183 hn184]
            show v3 = (op (op (op v1 (op (node v3 v3) (node p1651 p1651))) v1) v1)
            have hn185 : ¬ c1 (node v3 v3) (node p1651 p1651) := by
              intro h
              obtain ⟨p1705, p1706, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn186 : ¬ c2 (node v3 v3) (node p1651 p1651) := by
              intro h
              obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c3 (node v3 v3) (node p1651 p1651) := by
              intro h
              obtain ⟨p1711, p1712, p1713, p1714, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn188 : ¬ c4 (node v3 v3) (node p1651 p1651) := by
              intro h
              obtain ⟨p1715, p1716, p1717, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn185 hn186 hn187 hn188]
            show v3 = (op (op (op v1 (node (node v3 v3) (node p1651 p1651))) v1) v1)
            have hn189 : ¬ c1 v1 (node (node v3 v3) (node p1651 p1651)) := by
              intro h
              obtain ⟨p1718, p1719, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm190 : c2 v1 (node (node v3 v3) (node p1651 p1651))
            · obtain ⟨p1720, p1721, p1722, p1723, ea190, eb190⟩ := c2_elim hm190
              have e190_0 : (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) = v1 := by grind
              subst e190_0
              have e190_1 : (node (node p1720 p1720) (node p1720 p1720)) = v3 := by grind
              subst e190_1
              have e190_2 : (node p1720 p1720) = p1651 := by grind
              subst e190_2
              have e190_3 : p1720 = p1721 := by grind
              subst e190_3
              have e190_4 : (node p1720 p1720) = p1722 := by grind
              subst e190_4
              have e190_5 : (node p1720 p1720) = p1723 := by grind
              subst e190_5
              rw [op_c2 hn189 hm190]
              show (node (node p1720 p1720) (node p1720 p1720)) = (op (op p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720))))) (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))))
              have hn191 : ¬ c1 p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) := by
                intro h
                obtain ⟨p1738, p1739, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn192 : ¬ c2 p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) := by
                intro h
                obtain ⟨p1740, p1741, p1742, p1743, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c3 p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) := by
                intro h
                obtain ⟨p1744, p1745, p1746, p1747, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c4 p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) := by
                intro h
                obtain ⟨p1748, p1749, p1750, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn191 hn192 hn193 hn194]
              show (node (node p1720 p1720) (node p1720 p1720)) = (op (node p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720))))) (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))))
              have hy195 : c1 (node p1720 (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720))))) (node p1720 (node (node (node (node p1720 p1720) (node p1720 p1720)) (node (node p1720 p1720) (node p1720 p1720))) (node (node p1720 p1720) (node p1720 p1720)))) := c1_intro p1720 (node p1720 p1720)
              rw [op_c1 hy195]
              show (node (node p1720 p1720) (node p1720 p1720)) = (node (node p1720 p1720) (node p1720 p1720))
              rfl
            · by_cases hm196 : c3 v1 (node (node v3 v3) (node p1651 p1651))
              · obtain ⟨p1753, p1754, p1755, p1756, ea196, eb196⟩ := c3_elim hm196
                have e196_0 : (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) = v1 := by grind
                subst e196_0
                have e196_1 : (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) = p1651 := by grind
                subst e196_1
                have e196_2 : (node (node v3 v3) (node v3 v3)) = p1753 := by grind
                subst e196_2
                have e196_3 : (node v3 v3) = p1754 := by grind
                subst e196_3
                have e196_4 : (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) = p1755 := by grind
                subst e196_4
                have e196_5 : (node (node v3 v3) (node v3 v3)) = p1756 := by grind
                subst e196_5
                rw [op_c3 hn189 hm190 hm196]
                show v3 = (op (op (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))))))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))))
                have hn197 : ¬ c1 (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1775, p1776, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn198 : ¬ c2 (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1777, p1778, p1779, p1780, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn199 : ¬ c3 (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1781, p1782, p1783, p1784, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn200 : ¬ c4 (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1785, p1786, p1787, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn197 hn198 hn199 hn200]
                show v3 = (op (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))))))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))))
                have hn201 : ¬ c1 (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))))))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1788, p1789, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn202 : ¬ c2 (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))))))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := by
                  intro h
                  obtain ⟨p1790, p1791, p1792, p1793, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy203 : c3 (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))))))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))) (node (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))))))) := c3_intro (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3))) (node (node v3 v3) (node v3 v3)) v3 (node (node (node v3 v3) (node v3 v3)) (node (node v3 v3) (node v3 v3)))
                rw [op_c3 hn201 hn202 hy203]
                show v3 = v3
                rfl
              · by_cases hm204 : c4 v1 (node (node v3 v3) (node p1651 p1651))
                · obtain ⟨p1798, p1799, p1800, ea204, eb204⟩ := c4_elim hm204
                  have e204_0 : (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) = v1 := by grind
                  subst e204_0
                  have e204_1 : (node (node v3 v3) (node p1651 p1651)) = p1798 := by grind
                  subst e204_1
                  rw [op_c4 hn189 hm190 hm196 hm204]
                  show v3 = (op (op p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651)))) (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))))
                  have hn205 : ¬ c1 p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := by
                    intro h
                    obtain ⟨p1822, p1823, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn206 : ¬ c2 p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := by
                    intro h
                    obtain ⟨p1824, p1825, p1826, p1827, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn207 : ¬ c3 p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := by
                    intro h
                    obtain ⟨p1828, p1829, p1830, p1831, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn208 : ¬ c4 p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := by
                    intro h
                    obtain ⟨p1832, p1833, p1834, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn205 hn206 hn207 hn208]
                  show v3 = (op (node p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651)))) (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))))
                  have hn209 : ¬ c1 (node p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651)))) (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := by
                    intro h
                    obtain ⟨p1835, p1836, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy210 : c2 (node p1799 (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651)))) (node (node (node (node v3 v3) (node p1651 p1651)) (node (node p1799 p1799) p1800)) (node (node v3 v3) (node p1651 p1651))) := c2_intro p1799 v3 (node p1651 p1651) p1800
                  rw [op_c2 hn209 hy210]
                  show v3 = v3
                  rfl
                · rw [op_free hn189 hm190 hm196 hm204]
                  show v3 = (op (op (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1)
                  have hn211 : ¬ c1 (node v1 (node (node v3 v3) (node p1651 p1651))) v1 := by
                    intro h
                    obtain ⟨p1841, p1842, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn212 : ¬ c2 (node v1 (node (node v3 v3) (node p1651 p1651))) v1 := by
                    intro h
                    obtain ⟨p1843, p1844, p1845, p1846, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn213 : ¬ c3 (node v1 (node (node v3 v3) (node p1651 p1651))) v1 := by
                    intro h
                    obtain ⟨p1847, p1848, p1849, p1850, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn214 : ¬ c4 (node v1 (node (node v3 v3) (node p1651 p1651))) v1 := by
                    intro h
                    obtain ⟨p1851, p1852, p1853, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn211 hn212 hn213 hn214]
                  show v3 = (op (node (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1)
                  have hn215 : ¬ c1 (node (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1 := by
                    intro h
                    obtain ⟨p1854, p1855, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn216 : ¬ c2 (node (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1 := by
                    intro h
                    obtain ⟨p1856, p1857, p1858, p1859, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn217 : ¬ c3 (node (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1 := by
                    intro h
                    obtain ⟨p1860, p1861, p1862, p1863, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy218 : c4 (node (node v1 (node (node v3 v3) (node p1651 p1651))) v1) v1 := c4_intro v1 v3 (node p1651 p1651)
                  rw [op_c4 hn215 hn216 hn217 hy218]
                  show v3 = v3
                  rfl
          · rw [op_free hn177 hn178 hn179 hm180]
            show v0 = (op (op (op v1 (op (node v0 v0) (op p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
            have hn219 : ¬ c1 p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0) := by
              intro h
              obtain ⟨p1867, p1868, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c2 p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0) := by
              intro h
              obtain ⟨p1869, p1870, p1871, p1872, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn221 : ¬ c3 p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0) := by
              intro h
              obtain ⟨p1873, p1874, p1875, p1876, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn222 : ¬ c4 p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0) := by
              intro h
              obtain ⟨p1877, p1878, p1879, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn219 hn220 hn221 hn222]
            show v0 = (op (op (op v1 (op (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
            have hn223 : ¬ c1 (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)) := by
              intro h
              obtain ⟨p1880, p1881, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c2 (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)) := by
              intro h
              obtain ⟨p1882, p1883, p1884, p1885, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c3 (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)) := by
              intro h
              obtain ⟨p1886, p1887, p1888, p1889, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c4 (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)) := by
              intro h
              obtain ⟨p1890, p1891, p1892, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn223 hn224 hn225 hn226]
            show v0 = (op (op (op v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
            have hn227 : ¬ c1 v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) := by
              intro h
              obtain ⟨p1893, p1894, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn228 : ¬ c2 v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) := by
              intro h
              obtain ⟨p1895, p1896, p1897, p1898, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c3 v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) := by
              intro h
              obtain ⟨p1899, p1900, p1901, p1902, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm230 : c4 v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))
            · obtain ⟨p1903, p1904, p1905, ea230, eb230⟩ := c4_elim hm230
              have e230_0 : (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) = v1 := by grind
              subst e230_0
              have e230_1 : (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) = p1903 := by grind
              subst e230_1
              rw [op_c4 hn227 hn228 hn229 hm230]
              show v0 = (op (op p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))))) (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))))
              have hn231 : ¬ c1 p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := by
                intro h
                obtain ⟨p1922, p1923, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn232 : ¬ c2 p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := by
                intro h
                obtain ⟨p1924, p1925, p1926, p1927, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn233 : ¬ c3 p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := by
                intro h
                obtain ⟨p1928, p1929, p1930, p1931, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn234 : ¬ c4 p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := by
                intro h
                obtain ⟨p1932, p1933, p1934, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn231 hn232 hn233 hn234]
              show v0 = (op (node p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))))) (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))))
              have hn235 : ¬ c1 (node p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))))) (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := by
                intro h
                obtain ⟨p1935, p1936, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy236 : c2 (node p1904 (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))))) (node (node (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))) (node (node p1904 p1904) p1905)) (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) := c2_intro p1904 v0 (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)) p1905
              rw [op_c2 hn235 hy236]
              show v0 = v0
              rfl
            · rw [op_free hn227 hn228 hn229 hm230]
              show v0 = (op (op (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
              have hn237 : ¬ c1 (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1 := by
                intro h
                obtain ⟨p1941, p1942, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn238 : ¬ c2 (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1 := by
                intro h
                obtain ⟨p1943, p1944, p1945, p1946, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn239 : ¬ c3 (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1 := by
                intro h
                obtain ⟨p1947, p1948, p1949, p1950, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn240 : ¬ c4 (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1 := by
                intro h
                obtain ⟨p1951, p1952, p1953, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn237 hn238 hn239 hn240]
              show v0 = (op (node (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1)
              have hn241 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1 := by
                intro h
                obtain ⟨p1954, p1955, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn242 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1 := by
                intro h
                obtain ⟨p1956, p1957, p1958, p1959, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn243 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1 := by
                intro h
                obtain ⟨p1960, p1961, p1962, p1963, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy244 : c4 (node (node v1 (node (node v0 v0) (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0)))) v1) v1 := c4_intro v1 v0 (node p1651 (node (node (node v3 (node (node p1651 p1651) p1652)) v3) v0))
              rw [op_c4 hn241 hn242 hn243 hy244]
              show v0 = v0
              rfl
        · rw [op_free hm5 hm62 hm119 hm176]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (op v2 v0)))) v1) v1)
          by_cases hm245 : c1 v2 v0
          · obtain ⟨p1967, p1968, ea245, eb245⟩ := c1_elim hm245
            have e245_0 : (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = v0 := by grind
            subst e245_0
            have e245_1 : (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) = v2 := by grind
            subst e245_1
            rw [op_c1 hm245]
            show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (op (op v1 (op (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (op (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1)
            have hn246 : ¬ c1 (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968) := by
              intro h
              obtain ⟨p1984, p1985, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn247 : ¬ c2 (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968) := by
              intro h
              obtain ⟨p1986, p1987, p1988, p1989, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn248 : ¬ c3 (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968) := by
              intro h
              obtain ⟨p1990, p1991, p1992, p1993, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn249 : ¬ c4 (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968) := by
              intro h
              obtain ⟨p1994, p1995, p1996, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn246 hn247 hn248 hn249]
            show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (op (op v1 (op (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1)
            have hn250 : ¬ c1 (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)) := by
              intro h
              obtain ⟨p1997, p1998, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn251 : ¬ c2 (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)) := by
              intro h
              obtain ⟨p1999, p2000, p2001, p2002, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn252 : ¬ c3 (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)) := by
              intro h
              obtain ⟨p2003, p2004, p2005, p2006, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn253 : ¬ c4 (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)) := by
              intro h
              obtain ⟨p2007, p2008, p2009, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn250 hn251 hn252 hn253]
            show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (op (op v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1)
            have hn254 : ¬ c1 v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) := by
              intro h
              obtain ⟨p2010, p2011, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn255 : ¬ c2 v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) := by
              intro h
              obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn256 : ¬ c3 v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) := by
              intro h
              obtain ⟨p2016, p2017, p2018, p2019, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm257 : c4 v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))
            · obtain ⟨p2020, p2021, p2022, ea257, eb257⟩ := c4_elim hm257
              have e257_0 : (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) = v1 := by grind
              subst e257_0
              have e257_1 : (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) = p2020 := by grind
              subst e257_1
              rw [op_c4 hn254 hn255 hn256 hm257]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (op p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))))) (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))))
              have hn258 : ¬ c1 p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := by
                intro h
                obtain ⟨p2039, p2040, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn259 : ¬ c2 p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := by
                intro h
                obtain ⟨p2041, p2042, p2043, p2044, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c3 p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := by
                intro h
                obtain ⟨p2045, p2046, p2047, p2048, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn261 : ¬ c4 p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := by
                intro h
                obtain ⟨p2049, p2050, p2051, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn258 hn259 hn260 hn261]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (node p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))))) (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))))
              have hn262 : ¬ c1 (node p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))))) (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := by
                intro h
                obtain ⟨p2052, p2053, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy263 : c2 (node p2021 (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))))) (node (node (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))) (node (node p2021 p2021) p2022)) (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) := c2_intro p2021 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)) p2022
              rw [op_c2 hn262 hy263]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))
              rfl
            · rw [op_free hn254 hn255 hn256 hm257]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (op (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1)
              have hn264 : ¬ c1 (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1 := by
                intro h
                obtain ⟨p2058, p2059, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn265 : ¬ c2 (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1 := by
                intro h
                obtain ⟨p2060, p2061, p2062, p2063, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c3 (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1 := by
                intro h
                obtain ⟨p2064, p2065, p2066, p2067, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn267 : ¬ c4 (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1 := by
                intro h
                obtain ⟨p2068, p2069, p2070, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn264 hn265 hn266 hn267]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (op (node (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1)
              have hn268 : ¬ c1 (node (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1 := by
                intro h
                obtain ⟨p2071, p2072, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c2 (node (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1 := by
                intro h
                obtain ⟨p2073, p2074, p2075, p2076, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn270 : ¬ c3 (node (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1 := by
                intro h
                obtain ⟨p2077, p2078, p2079, p2080, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy271 : c4 (node (node v1 (node (node (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968)))) v1) v1 := c4_intro v1 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) (node (node (node p1967 (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))) v3) (node (node p1967 p1967) p1968))
              rw [op_c4 hn268 hn269 hn270 hy271]
              show (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968))) = (node p1967 (node (node (node (node p1967 p1967) p1968) (node (node p1967 p1967) p1968)) (node (node p1967 p1967) p1968)))
              rfl
          · by_cases hm272 : c2 v2 v0
            · obtain ⟨p2084, p2085, p2086, p2087, ea272, eb272⟩ := c2_elim hm272
              have e272_0 : (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = v0 := by grind
              subst e272_0
              have e272_1 : (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) = v2 := by grind
              subst e272_1
              rw [op_c2 hm245 hm272]
              show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (op (op v1 (op (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (op (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1)
              have hn273 : ¬ c1 (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085 := by
                intro h
                obtain ⟨p2107, p2108, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn274 : ¬ c2 (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085 := by
                intro h
                obtain ⟨p2109, p2110, p2111, p2112, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn275 : ¬ c3 (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085 := by
                intro h
                obtain ⟨p2113, p2114, p2115, p2116, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm276 : c4 (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085
              · obtain ⟨p2117, p2118, p2119, ea276, eb276⟩ := c4_elim hm276
                have e276_0 : v3 = p2084 := by grind
                subst e276_0
                have e276_1 : v3 = p2085 := by grind
                subst e276_1
                have e276_2 : p2086 = p2087 := by grind
                subst e276_2
                have e276_3 : v3 = p2117 := by grind
                subst e276_3
                have e276_4 : (node (node v3 v3) p2086) = p2118 := by grind
                subst e276_4
                have e276_5 : (node (node v3 v3) p2086) = p2119 := by grind
                subst e276_5
                rw [op_c4 hn273 hn274 hn275 hm276]
                show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (op (op v1 (op (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1)
                have hn277 : ¬ c1 (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086) := by
                  intro h
                  obtain ⟨p2138, p2139, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn278 : ¬ c2 (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086) := by
                  intro h
                  obtain ⟨p2140, p2141, p2142, p2143, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn279 : ¬ c3 (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086) := by
                  intro h
                  obtain ⟨p2144, p2145, p2146, p2147, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn280 : ¬ c4 (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086) := by
                  intro h
                  obtain ⟨p2148, p2149, p2150, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn277 hn278 hn279 hn280]
                show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (op (op v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1)
                have hn281 : ¬ c1 v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) := by
                  intro h
                  obtain ⟨p2151, p2152, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn282 : ¬ c2 v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) := by
                  intro h
                  obtain ⟨p2153, p2154, p2155, p2156, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn283 : ¬ c3 v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) := by
                  intro h
                  obtain ⟨p2157, p2158, p2159, p2160, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm284 : c4 v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))
                · obtain ⟨p2161, p2162, p2163, ea284, eb284⟩ := c4_elim hm284
                  have e284_0 : (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) = v1 := by grind
                  subst e284_0
                  have e284_1 : (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) = p2161 := by grind
                  subst e284_1
                  rw [op_c4 hn281 hn282 hn283 hm284]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (op p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)))) (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))))
                  have hn285 : ¬ c1 p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := by
                    intro h
                    obtain ⟨p2182, p2183, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn286 : ¬ c2 p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := by
                    intro h
                    obtain ⟨p2184, p2185, p2186, p2187, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn287 : ¬ c3 p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := by
                    intro h
                    obtain ⟨p2188, p2189, p2190, p2191, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn288 : ¬ c4 p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := by
                    intro h
                    obtain ⟨p2192, p2193, p2194, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn285 hn286 hn287 hn288]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (node p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)))) (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))))
                  have hn289 : ¬ c1 (node p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)))) (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := by
                    intro h
                    obtain ⟨p2195, p2196, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy290 : c2 (node p2162 (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)))) (node (node (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086)) (node (node p2162 p2162) p2163)) (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) := c2_intro p2162 (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node v3 v3) p2086) p2163
                  rw [op_c2 hn289 hy290]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))
                  rfl
                · rw [op_free hn281 hn282 hn283 hm284]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (op (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1)
                  have hn291 : ¬ c1 (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1 := by
                    intro h
                    obtain ⟨p2201, p2202, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn292 : ¬ c2 (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1 := by
                    intro h
                    obtain ⟨p2203, p2204, p2205, p2206, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn293 : ¬ c3 (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1 := by
                    intro h
                    obtain ⟨p2207, p2208, p2209, p2210, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn294 : ¬ c4 (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1 := by
                    intro h
                    obtain ⟨p2211, p2212, p2213, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn291 hn292 hn293 hn294]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (op (node (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1)
                  have hn295 : ¬ c1 (node (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1 := by
                    intro h
                    obtain ⟨p2214, p2215, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn296 : ¬ c2 (node (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1 := by
                    intro h
                    obtain ⟨p2216, p2217, p2218, p2219, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn297 : ¬ c3 (node (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1 := by
                    intro h
                    obtain ⟨p2220, p2221, p2222, p2223, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy298 : c4 (node (node v1 (node (node (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))) (node (node v3 v3) p2086))) v1) v1 := c4_intro v1 (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)
                  rw [op_c4 hn295 hn296 hn297 hy298]
                  show (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086)) = (node (node (node (node v3 v3) p2086) (node (node v3 v3) p2086)) (node (node v3 v3) p2086))
                  rfl
              · rw [op_free hn273 hn274 hn275 hm276]
                show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (op (op v1 (op (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1)
                have hn299 : ¬ c1 (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085) := by
                  intro h
                  obtain ⟨p2227, p2228, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn300 : ¬ c2 (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085) := by
                  intro h
                  obtain ⟨p2229, p2230, p2231, p2232, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn301 : ¬ c3 (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085) := by
                  intro h
                  obtain ⟨p2233, p2234, p2235, p2236, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn302 : ¬ c4 (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085) := by
                  intro h
                  obtain ⟨p2237, p2238, p2239, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn299 hn300 hn301 hn302]
                show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (op (op v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1)
                have hn303 : ¬ c1 v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) := by
                  intro h
                  obtain ⟨p2240, p2241, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn304 : ¬ c2 v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) := by
                  intro h
                  obtain ⟨p2242, p2243, p2244, p2245, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn305 : ¬ c3 v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) := by
                  intro h
                  obtain ⟨p2246, p2247, p2248, p2249, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm306 : c4 v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))
                · obtain ⟨p2250, p2251, p2252, ea306, eb306⟩ := c4_elim hm306
                  have e306_0 : (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) = v1 := by grind
                  subst e306_0
                  have e306_1 : (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) = p2250 := by grind
                  subst e306_1
                  rw [op_c4 hn303 hn304 hn305 hm306]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (op p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)))) (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))))
                  have hn307 : ¬ c1 p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := by
                    intro h
                    obtain ⟨p2274, p2275, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn308 : ¬ c2 p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := by
                    intro h
                    obtain ⟨p2276, p2277, p2278, p2279, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn309 : ¬ c3 p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := by
                    intro h
                    obtain ⟨p2280, p2281, p2282, p2283, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn310 : ¬ c4 p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := by
                    intro h
                    obtain ⟨p2284, p2285, p2286, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn307 hn308 hn309 hn310]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (node p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)))) (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))))
                  have hn311 : ¬ c1 (node p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)))) (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := by
                    intro h
                    obtain ⟨p2287, p2288, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy312 : c2 (node p2251 (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)))) (node (node (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)) (node (node p2251 p2251) p2252)) (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) := c2_intro p2251 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085) p2252
                  rw [op_c2 hn311 hy312]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))
                  rfl
                · rw [op_free hn303 hn304 hn305 hm306]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (op (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1)
                  have hn313 : ¬ c1 (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1 := by
                    intro h
                    obtain ⟨p2293, p2294, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn314 : ¬ c2 (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1 := by
                    intro h
                    obtain ⟨p2295, p2296, p2297, p2298, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn315 : ¬ c3 (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1 := by
                    intro h
                    obtain ⟨p2299, p2300, p2301, p2302, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn316 : ¬ c4 (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1 := by
                    intro h
                    obtain ⟨p2303, p2304, p2305, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn313 hn314 hn315 hn316]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (op (node (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1)
                  have hn317 : ¬ c1 (node (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1 := by
                    intro h
                    obtain ⟨p2306, p2307, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn318 : ¬ c2 (node (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1 := by
                    intro h
                    obtain ⟨p2308, p2309, p2310, p2311, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn319 : ¬ c3 (node (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1 := by
                    intro h
                    obtain ⟨p2312, p2313, p2314, p2315, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy320 : c4 (node (node v1 (node (node (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085))) v1) v1 := c4_intro v1 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) (node (node (node p2084 (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))) v3) p2085)
                  rw [op_c4 hn317 hn318 hn319 hy320]
                  show (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086)) = (node (node (node (node p2085 p2085) p2086) (node (node p2084 p2084) p2087)) (node (node p2085 p2085) p2086))
                  rfl
            · by_cases hm321 : c3 v2 v0
              · obtain ⟨p2319, p2320, p2321, p2322, ea321, eb321⟩ := c3_elim hm321
                have e321_0 : (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = v0 := by grind
                subst e321_0
                have e321_1 : (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) = v2 := by grind
                subst e321_1
                rw [op_c3 hm245 hm272 hm321]
                show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (op (op v1 (op (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (op (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1)
                have hn322 : ¬ c1 (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321 := by
                  intro h
                  obtain ⟨p2346, p2347, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn323 : ¬ c2 (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321 := by
                  intro h
                  obtain ⟨p2348, p2349, p2350, p2351, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn324 : ¬ c3 (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321 := by
                  intro h
                  obtain ⟨p2352, p2353, p2354, p2355, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm325 : c4 (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321
                · obtain ⟨p2356, p2357, p2358, ea325, eb325⟩ := c4_elim hm325
                  have e325_0 : p2319 = v3 := by grind
                  subst e325_0
                  have e325_1 : (node p2357 p2357) = p2320 := by grind
                  subst e325_1
                  have e325_2 : p2319 = p2321 := by grind
                  subst e325_2
                  have e325_3 : p2319 = p2356 := by grind
                  subst e325_3
                  have e325_4 : (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))) = p2358 := by grind
                  subst e325_4
                  rw [op_c4 hn322 hn323 hn324 hm325]
                  show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (op (op v1 (op (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1)
                  have hn326 : ¬ c1 (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357 := by
                    intro h
                    obtain ⟨p2381, p2382, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn327 : ¬ c2 (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357 := by
                    intro h
                    obtain ⟨p2383, p2384, p2385, p2386, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn328 : ¬ c3 (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357 := by
                    intro h
                    obtain ⟨p2387, p2388, p2389, p2390, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn329 : ¬ c4 (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357 := by
                    intro h
                    obtain ⟨p2391, p2392, p2393, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn326 hn327 hn328 hn329]
                  show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (op (op v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1)
                  have hn330 : ¬ c1 v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) := by
                    intro h
                    obtain ⟨p2394, p2395, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn331 : ¬ c2 v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) := by
                    intro h
                    obtain ⟨p2396, p2397, p2398, p2399, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn332 : ¬ c3 v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) := by
                    intro h
                    obtain ⟨p2400, p2401, p2402, p2403, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm333 : c4 v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)
                  · obtain ⟨p2404, p2405, p2406, ea333, eb333⟩ := c4_elim hm333
                    have e333_0 : (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) = v1 := by grind
                    subst e333_0
                    have e333_1 : (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) = p2404 := by grind
                    subst e333_1
                    rw [op_c4 hn330 hn331 hn332 hm333]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (op p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357))) (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)))
                    have hn334 : ¬ c1 p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := by
                      intro h
                      obtain ⟨p2429, p2430, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn335 : ¬ c2 p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := by
                      intro h
                      obtain ⟨p2431, p2432, p2433, p2434, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn336 : ¬ c3 p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := by
                      intro h
                      obtain ⟨p2435, p2436, p2437, p2438, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn337 : ¬ c4 p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := by
                      intro h
                      obtain ⟨p2439, p2440, p2441, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn334 hn335 hn336 hn337]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (node p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357))) (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)))
                    have hn338 : ¬ c1 (node p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357))) (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := by
                      intro h
                      obtain ⟨p2442, p2443, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy339 : c2 (node p2405 (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357))) (node (node (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357) (node (node p2405 p2405) p2406)) (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) := c2_intro p2405 (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) p2357 p2406
                    rw [op_c2 hn338 hy339]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))
                    rfl
                  · rw [op_free hn330 hn331 hn332 hm333]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (op (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1)
                    have hn340 : ¬ c1 (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1 := by
                      intro h
                      obtain ⟨p2448, p2449, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn341 : ¬ c2 (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1 := by
                      intro h
                      obtain ⟨p2450, p2451, p2452, p2453, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn342 : ¬ c3 (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1 := by
                      intro h
                      obtain ⟨p2454, p2455, p2456, p2457, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn343 : ¬ c4 (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1 := by
                      intro h
                      obtain ⟨p2458, p2459, p2460, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn340 hn341 hn342 hn343]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (op (node (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1)
                    have hn344 : ¬ c1 (node (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1 := by
                      intro h
                      obtain ⟨p2461, p2462, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn345 : ¬ c2 (node (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1 := by
                      intro h
                      obtain ⟨p2463, p2464, p2465, p2466, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn346 : ¬ c3 (node (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1 := by
                      intro h
                      obtain ⟨p2467, p2468, p2469, p2470, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy347 : c4 (node (node v1 (node (node (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))) p2357)) v1) v1 := c4_intro v1 (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) p2357
                    rw [op_c4 hn344 hn345 hn346 hy347]
                    show (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322)))) = (node (node p2357 p2357) (node (node p2319 p2319) (node (node p2319 p2319) (node (node (node p2357 p2357) (node p2357 p2357)) p2322))))
                    rfl
                · rw [op_free hn322 hn323 hn324 hm325]
                  show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (op (op v1 (op (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1)
                  have hn348 : ¬ c1 (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321) := by
                    intro h
                    obtain ⟨p2474, p2475, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn349 : ¬ c2 (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321) := by
                    intro h
                    obtain ⟨p2476, p2477, p2478, p2479, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn350 : ¬ c3 (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321) := by
                    intro h
                    obtain ⟨p2480, p2481, p2482, p2483, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn351 : ¬ c4 (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321) := by
                    intro h
                    obtain ⟨p2484, p2485, p2486, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn348 hn349 hn350 hn351]
                  show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (op (op v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1)
                  have hn352 : ¬ c1 v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) := by
                    intro h
                    obtain ⟨p2487, p2488, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn353 : ¬ c2 v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) := by
                    intro h
                    obtain ⟨p2489, p2490, p2491, p2492, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn354 : ¬ c3 v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) := by
                    intro h
                    obtain ⟨p2493, p2494, p2495, p2496, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm355 : c4 v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))
                  · obtain ⟨p2497, p2498, p2499, ea355, eb355⟩ := c4_elim hm355
                    have e355_0 : (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) = v1 := by grind
                    subst e355_0
                    have e355_1 : (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) = p2497 := by grind
                    subst e355_1
                    rw [op_c4 hn352 hn353 hn354 hm355]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (op p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)))) (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))))
                    have hn356 : ¬ c1 p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := by
                      intro h
                      obtain ⟨p2525, p2526, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn357 : ¬ c2 p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := by
                      intro h
                      obtain ⟨p2527, p2528, p2529, p2530, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn358 : ¬ c3 p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := by
                      intro h
                      obtain ⟨p2531, p2532, p2533, p2534, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn359 : ¬ c4 p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := by
                      intro h
                      obtain ⟨p2535, p2536, p2537, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn356 hn357 hn358 hn359]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (node p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)))) (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))))
                    have hn360 : ¬ c1 (node p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)))) (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := by
                      intro h
                      obtain ⟨p2538, p2539, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy361 : c2 (node p2498 (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)))) (node (node (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)) (node (node p2498 p2498) p2499)) (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) := c2_intro p2498 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321) p2499
                    rw [op_c2 hn360 hy361]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))
                    rfl
                  · rw [op_free hn352 hn353 hn354 hm355]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (op (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1)
                    have hn362 : ¬ c1 (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1 := by
                      intro h
                      obtain ⟨p2544, p2545, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn363 : ¬ c2 (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1 := by
                      intro h
                      obtain ⟨p2546, p2547, p2548, p2549, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn364 : ¬ c3 (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1 := by
                      intro h
                      obtain ⟨p2550, p2551, p2552, p2553, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn365 : ¬ c4 (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1 := by
                      intro h
                      obtain ⟨p2554, p2555, p2556, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn362 hn363 hn364 hn365]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (op (node (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1)
                    have hn366 : ¬ c1 (node (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1 := by
                      intro h
                      obtain ⟨p2557, p2558, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn367 : ¬ c2 (node (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1 := by
                      intro h
                      obtain ⟨p2559, p2560, p2561, p2562, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn368 : ¬ c3 (node (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1 := by
                      intro h
                      obtain ⟨p2563, p2564, p2565, p2566, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy369 : c4 (node (node v1 (node (node (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321))) v1) v1 := c4_intro v1 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) (node (node (node p2319 (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))) v3) p2321)
                    rw [op_c4 hn366 hn367 hn368 hy369]
                    show (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322)))) = (node p2320 (node (node p2321 p2321) (node (node p2319 p2319) (node (node p2320 p2320) p2322))))
                    rfl
              · by_cases hm370 : c4 v2 v0
                · obtain ⟨p2570, p2571, p2572, ea370, eb370⟩ := c4_elim hm370
                  have e370_0 : (node (node v0 (node (node p2571 p2571) p2572)) v0) = v2 := by grind
                  subst e370_0
                  have e370_1 : v0 = p2570 := by grind
                  subst e370_1
                  rw [op_c4 hm245 hm272 hm321 hm370]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1)
                  have hn371 : ¬ c1 (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571 := by
                    intro h
                    obtain ⟨p2599, p2600, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn372 : ¬ c2 (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571 := by
                    intro h
                    obtain ⟨p2601, p2602, p2603, p2604, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn373 : ¬ c3 (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571 := by
                    intro h
                    obtain ⟨p2605, p2606, p2607, p2608, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn374 : ¬ c4 (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571 := by
                    intro h
                    obtain ⟨p2609, p2610, p2611, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn371 hn372 hn373 hn374]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1)
                  have hn375 : ¬ c1 (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571) := by
                    intro h
                    obtain ⟨p2612, p2613, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn376 : ¬ c2 (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571) := by
                    intro h
                    obtain ⟨p2614, p2615, p2616, p2617, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn377 : ¬ c3 (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571) := by
                    intro h
                    obtain ⟨p2618, p2619, p2620, p2621, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn378 : ¬ c4 (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571) := by
                    intro h
                    obtain ⟨p2622, p2623, p2624, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn375 hn376 hn377 hn378]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1)
                  have hn379 : ¬ c1 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) := by
                    intro h
                    obtain ⟨p2625, p2626, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn380 : ¬ c2 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) := by
                    intro h
                    obtain ⟨p2627, p2628, p2629, p2630, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm381 : c3 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))
                  · obtain ⟨p2631, p2632, p2633, p2634, ea381, eb381⟩ := c3_elim hm381
                    have e381_0 : (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) = v1 := by grind
                    subst e381_0
                    have e381_1 : (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) = v3 := by grind
                    subst e381_1
                    have e381_2 : (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) = p2571 := by grind
                    subst e381_2
                    have e381_3 : (node v0 v0) = p2632 := by grind
                    subst e381_3
                    have e381_4 : (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) = p2633 := by grind
                    subst e381_4
                    rw [op_c3 hn379 hn380 hm381]
                    show v0 = (op (op (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)))))) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))))
                    have hn382 : ¬ c1 (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2662, p2663, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn383 : ¬ c2 (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2664, p2665, p2666, p2667, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn384 : ¬ c3 (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2668, p2669, p2670, p2671, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn385 : ¬ c4 (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2672, p2673, p2674, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn382 hn383 hn384 hn385]
                    show v0 = (op (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)))))) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))))
                    have hn386 : ¬ c1 (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)))))) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2675, p2676, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn387 : ¬ c2 (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)))))) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := by
                      intro h
                      obtain ⟨p2677, p2678, p2679, p2680, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy388 : c3 (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)))))) (node p2631 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))))) := c3_intro (node (node v0 (node (node (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634)) (node (node p2631 p2631) (node (node (node v0 v0) (node v0 v0)) p2634))) p2572)) v0) p2631 v0 (node (node (node v0 v0) (node v0 v0)) p2634)
                    rw [op_c3 hn386 hn387 hy388]
                    show v0 = v0
                    rfl
                  · by_cases hm389 : c4 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))
                    · obtain ⟨p2685, p2686, p2687, ea389, eb389⟩ := c4_elim hm389
                      have e389_0 : (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) = v1 := by grind
                      subst e389_0
                      have e389_1 : (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) = p2685 := by grind
                      subst e389_1
                      rw [op_c4 hn379 hn380 hm381 hm389]
                      show v0 = (op (op p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)))) (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))))
                      have hn390 : ¬ c1 p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := by
                        intro h
                        obtain ⟨p2718, p2719, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn391 : ¬ c2 p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := by
                        intro h
                        obtain ⟨p2720, p2721, p2722, p2723, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn392 : ¬ c3 p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := by
                        intro h
                        obtain ⟨p2724, p2725, p2726, p2727, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn393 : ¬ c4 p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := by
                        intro h
                        obtain ⟨p2728, p2729, p2730, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn390 hn391 hn392 hn393]
                      show v0 = (op (node p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)))) (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))))
                      have hn394 : ¬ c1 (node p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)))) (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := by
                        intro h
                        obtain ⟨p2731, p2732, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy395 : c2 (node p2686 (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)))) (node (node (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)) (node (node p2686 p2686) p2687)) (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) := c2_intro p2686 v0 (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571) p2687
                      rw [op_c2 hn394 hy395]
                      show v0 = v0
                      rfl
                    · rw [op_free hn379 hn380 hm381 hm389]
                      show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1)
                      have hn396 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1 := by
                        intro h
                        obtain ⟨p2737, p2738, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn397 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1 := by
                        intro h
                        obtain ⟨p2739, p2740, p2741, p2742, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn398 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1 := by
                        intro h
                        obtain ⟨p2743, p2744, p2745, p2746, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn399 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1 := by
                        intro h
                        obtain ⟨p2747, p2748, p2749, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn396 hn397 hn398 hn399]
                      show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1)
                      have hn400 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1 := by
                        intro h
                        obtain ⟨p2750, p2751, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn401 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1 := by
                        intro h
                        obtain ⟨p2752, p2753, p2754, p2755, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn402 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1 := by
                        intro h
                        obtain ⟨p2756, p2757, p2758, p2759, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy403 : c4 (node (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571))) v1) v1 := c4_intro v1 v0 (node (node (node (node v0 (node (node p2571 p2571) p2572)) v0) v3) p2571)
                      rw [op_c4 hn400 hn401 hn402 hy403]
                      show v0 = v0
                      rfl
                · rw [op_free hm245 hm272 hm321 hm370]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (node v2 v0)))) v1) v1)
                  by_cases hm404 : c1 (node v2 v3) (node v2 v0)
                  · obtain ⟨p2763, p2764, ea404, eb404⟩ := c1_elim hm404
                    have e404_0 : (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = v0 := by grind
                    subst e404_0
                    have e404_1 : (node v2 (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) = v3 := by grind
                    subst e404_1
                    have e404_2 : v2 = p2763 := by grind
                    subst e404_2
                    rw [op_c1 hm404]
                    show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (op (op v1 (op (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1)
                    have hn405 : ¬ c1 (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764) := by
                      intro h
                      obtain ⟨p2793, p2794, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn406 : ¬ c2 (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764) := by
                      intro h
                      obtain ⟨p2795, p2796, p2797, p2798, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn407 : ¬ c3 (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764) := by
                      intro h
                      obtain ⟨p2799, p2800, p2801, p2802, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn408 : ¬ c4 (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764) := by
                      intro h
                      obtain ⟨p2803, p2804, p2805, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn405 hn406 hn407 hn408]
                    show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (op (op v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1)
                    have hn409 : ¬ c1 v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) := by
                      intro h
                      obtain ⟨p2806, p2807, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn410 : ¬ c2 v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) := by
                      intro h
                      obtain ⟨p2808, p2809, p2810, p2811, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn411 : ¬ c3 v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) := by
                      intro h
                      obtain ⟨p2812, p2813, p2814, p2815, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    by_cases hm412 : c4 v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))
                    · obtain ⟨p2816, p2817, p2818, ea412, eb412⟩ := c4_elim hm412
                      have e412_0 : (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) = v1 := by grind
                      subst e412_0
                      have e412_1 : (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) = p2816 := by grind
                      subst e412_1
                      rw [op_c4 hn409 hn410 hn411 hm412]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (op p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)))) (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))))
                      have hn413 : ¬ c1 p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := by
                        intro h
                        obtain ⟨p2848, p2849, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn414 : ¬ c2 p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := by
                        intro h
                        obtain ⟨p2850, p2851, p2852, p2853, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn415 : ¬ c3 p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := by
                        intro h
                        obtain ⟨p2854, p2855, p2856, p2857, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn416 : ¬ c4 p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := by
                        intro h
                        obtain ⟨p2858, p2859, p2860, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn413 hn414 hn415 hn416]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (node p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)))) (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))))
                      have hn417 : ¬ c1 (node p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)))) (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := by
                        intro h
                        obtain ⟨p2861, p2862, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy418 : c2 (node p2817 (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)))) (node (node (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764)) (node (node p2817 p2817) p2818)) (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) := c2_intro p2817 (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node v2 v2) p2764) p2818
                      rw [op_c2 hn417 hy418]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))
                      rfl
                    · rw [op_free hn409 hn410 hn411 hm412]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (op (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1)
                      have hn419 : ¬ c1 (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1 := by
                        intro h
                        obtain ⟨p2867, p2868, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn420 : ¬ c2 (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1 := by
                        intro h
                        obtain ⟨p2869, p2870, p2871, p2872, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn421 : ¬ c3 (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1 := by
                        intro h
                        obtain ⟨p2873, p2874, p2875, p2876, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn422 : ¬ c4 (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1 := by
                        intro h
                        obtain ⟨p2877, p2878, p2879, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn419 hn420 hn421 hn422]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (op (node (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1)
                      have hn423 : ¬ c1 (node (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1 := by
                        intro h
                        obtain ⟨p2880, p2881, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn424 : ¬ c2 (node (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1 := by
                        intro h
                        obtain ⟨p2882, p2883, p2884, p2885, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn425 : ¬ c3 (node (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1 := by
                        intro h
                        obtain ⟨p2886, p2887, p2888, p2889, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy426 : c4 (node (node v1 (node (node (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))) (node (node v2 v2) p2764))) v1) v1 := c4_intro v1 (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)
                      rw [op_c4 hn423 hn424 hn425 hy426]
                      show (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764)) = (node (node (node (node v2 v2) p2764) (node (node v2 v2) p2764)) (node (node v2 v2) p2764))
                      rfl
                  · have hn427 : ¬ c2 (node v2 v3) (node v2 v0) := by
                      intro h
                      obtain ⟨p2893, p2894, p2895, p2896, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    by_cases hm428 : c3 (node v2 v3) (node v2 v0)
                    · obtain ⟨p2897, p2898, p2899, p2900, ea428, eb428⟩ := c3_elim hm428
                      have e428_0 : (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = v0 := by grind
                      subst e428_0
                      have e428_1 : (node v2 (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) = v3 := by grind
                      subst e428_1
                      have e428_2 : v2 = p2897 := by grind
                      subst e428_2
                      have e428_3 : v2 = p2898 := by grind
                      subst e428_3
                      rw [op_c3 hm404 hn427 hm428]
                      show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (op (op v1 (op (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1)
                      have hn429 : ¬ c1 (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899 := by
                        intro h
                        obtain ⟨p2933, p2934, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn430 : ¬ c2 (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899 := by
                        intro h
                        obtain ⟨p2935, p2936, p2937, p2938, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn431 : ¬ c3 (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899 := by
                        intro h
                        obtain ⟨p2939, p2940, p2941, p2942, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn432 : ¬ c4 (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899 := by
                        intro h
                        obtain ⟨p2943, p2944, p2945, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn429 hn430 hn431 hn432]
                      show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (op (op v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1)
                      have hn433 : ¬ c1 v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) := by
                        intro h
                        obtain ⟨p2946, p2947, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn434 : ¬ c2 v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) := by
                        intro h
                        obtain ⟨p2948, p2949, p2950, p2951, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn435 : ¬ c3 v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) := by
                        intro h
                        obtain ⟨p2952, p2953, p2954, p2955, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm436 : c4 v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)
                      · obtain ⟨p2956, p2957, p2958, ea436, eb436⟩ := c4_elim hm436
                        have e436_0 : (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) = v1 := by grind
                        subst e436_0
                        have e436_1 : (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) = p2956 := by grind
                        subst e436_1
                        rw [op_c4 hn433 hn434 hn435 hm436]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (op p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899))) (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)))
                        have hn437 : ¬ c1 p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := by
                          intro h
                          obtain ⟨p2990, p2991, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn438 : ¬ c2 p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := by
                          intro h
                          obtain ⟨p2992, p2993, p2994, p2995, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn439 : ¬ c3 p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := by
                          intro h
                          obtain ⟨p2996, p2997, p2998, p2999, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn440 : ¬ c4 p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := by
                          intro h
                          obtain ⟨p3000, p3001, p3002, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn437 hn438 hn439 hn440]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (node p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899))) (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)))
                        have hn441 : ¬ c1 (node p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899))) (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := by
                          intro h
                          obtain ⟨p3003, p3004, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy442 : c2 (node p2957 (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899))) (node (node (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899) (node (node p2957 p2957) p2958)) (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) := c2_intro p2957 (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) p2899 p2958
                        rw [op_c2 hn441 hy442]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))
                        rfl
                      · rw [op_free hn433 hn434 hn435 hm436]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (op (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1)
                        have hn443 : ¬ c1 (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1 := by
                          intro h
                          obtain ⟨p3009, p3010, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn444 : ¬ c2 (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1 := by
                          intro h
                          obtain ⟨p3011, p3012, p3013, p3014, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn445 : ¬ c3 (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1 := by
                          intro h
                          obtain ⟨p3015, p3016, p3017, p3018, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn446 : ¬ c4 (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1 := by
                          intro h
                          obtain ⟨p3019, p3020, p3021, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn443 hn444 hn445 hn446]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (op (node (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1)
                        have hn447 : ¬ c1 (node (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1 := by
                          intro h
                          obtain ⟨p3022, p3023, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn448 : ¬ c2 (node (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1 := by
                          intro h
                          obtain ⟨p3024, p3025, p3026, p3027, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn449 : ¬ c3 (node (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1 := by
                          intro h
                          obtain ⟨p3028, p3029, p3030, p3031, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy450 : c4 (node (node v1 (node (node (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))) p2899)) v1) v1 := c4_intro v1 (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) p2899
                        rw [op_c4 hn447 hn448 hn449 hy450]
                        show (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900))) = (node (node p2899 p2899) (node (node v2 v2) (node (node v2 v2) p2900)))
                        rfl
                    · have hn451 : ¬ c4 (node v2 v3) (node v2 v0) := by
                        intro h
                        obtain ⟨p3035, p3036, p3037, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hm404 hn427 hm428 hn451]
                      show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1)
                      have hn452 : ¬ c1 (node v0 v0) (node (node v2 v3) (node v2 v0)) := by
                        intro h
                        obtain ⟨p3038, p3039, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn453 : ¬ c2 (node v0 v0) (node (node v2 v3) (node v2 v0)) := by
                        intro h
                        obtain ⟨p3040, p3041, p3042, p3043, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn454 : ¬ c3 (node v0 v0) (node (node v2 v3) (node v2 v0)) := by
                        intro h
                        obtain ⟨p3044, p3045, p3046, p3047, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn455 : ¬ c4 (node v0 v0) (node (node v2 v3) (node v2 v0)) := by
                        intro h
                        obtain ⟨p3048, p3049, p3050, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn452 hn453 hn454 hn455]
                      show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1)
                      have hn456 : ¬ c1 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0))) := by
                        intro h
                        obtain ⟨p3051, p3052, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn457 : ¬ c2 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0))) := by
                        intro h
                        obtain ⟨p3053, p3054, p3055, p3056, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn458 : ¬ c3 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0))) := by
                        intro h
                        obtain ⟨p3057, p3058, p3059, p3060, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm459 : c4 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))
                      · obtain ⟨p3061, p3062, p3063, ea459, eb459⟩ := c4_elim hm459
                        have e459_0 : (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) = v1 := by grind
                        subst e459_0
                        have e459_1 : (node (node v0 v0) (node (node v2 v3) (node v2 v0))) = p3061 := by grind
                        subst e459_1
                        rw [op_c4 hn456 hn457 hn458 hm459]
                        show v0 = (op (op p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))))
                        have hn460 : ¬ c1 p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := by
                          intro h
                          obtain ⟨p3099, p3100, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn461 : ¬ c2 p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := by
                          intro h
                          obtain ⟨p3101, p3102, p3103, p3104, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn462 : ¬ c3 p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := by
                          intro h
                          obtain ⟨p3105, p3106, p3107, p3108, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn463 : ¬ c4 p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := by
                          intro h
                          obtain ⟨p3109, p3110, p3111, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn460 hn461 hn462 hn463]
                        show v0 = (op (node p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))))
                        have hn464 : ¬ c1 (node p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := by
                          intro h
                          obtain ⟨p3112, p3113, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy465 : c2 (node p3062 (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v2 v0))) (node (node p3062 p3062) p3063)) (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) := c2_intro p3062 v0 (node (node v2 v3) (node v2 v0)) p3063
                        rw [op_c2 hn464 hy465]
                        show v0 = v0
                        rfl
                      · rw [op_free hn456 hn457 hn458 hm459]
                        show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1)
                        have hn466 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1 := by
                          intro h
                          obtain ⟨p3118, p3119, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn467 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1 := by
                          intro h
                          obtain ⟨p3120, p3121, p3122, p3123, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn468 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1 := by
                          intro h
                          obtain ⟨p3124, p3125, p3126, p3127, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn469 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1 := by
                          intro h
                          obtain ⟨p3128, p3129, p3130, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn466 hn467 hn468 hn469]
                        show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1)
                        have hn470 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1 := by
                          intro h
                          obtain ⟨p3131, p3132, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn471 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1 := by
                          intro h
                          obtain ⟨p3133, p3134, p3135, p3136, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn472 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1 := by
                          intro h
                          obtain ⟨p3137, p3138, p3139, p3140, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy473 : c4 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))) v1) v1 := c4_intro v1 v0 (node (node v2 v3) (node v2 v0))
                        rw [op_c4 hn470 hn471 hn472 hy473]
                        show v0 = v0
                        rfl

end MDLab.TermModel.Aa987aefdc4

#print axioms MDLab.TermModel.Aa987aefdc4.law
