/-!
# A term model for  x = ((y*((x*x)*(z*w)))*y)*y  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Acb82a032d7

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

/-- rule 5:  (node (node X0 (node (node X1 X1) (node X2 X3))) X0) * X0  ->  X1 -/
def c5 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (node (l (r (r (l a)))) (r (r (r (l a))))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node (node X1 X1) (node X2 X3))) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (l (r (r (l a)))), (r (r (r (l a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 (node (node X0 (node (node X1 X1) (node X2 X3))) X0) X0 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else if c2 a b then (l (l (l (l (r a))))) else if c3 a b then (l (l (r (r a)))) else if c4 a b then (l (l (r (l a)))) else if c5 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l a) (l a)) (r (l (l (r (r a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (r a))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (r (r a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v2 v3))) v1) v1) := by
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
  have hn5 : ¬ c5 v0 v0 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5]
  show v0 = (op (op (op v1 (op (node v0 v0) (op v2 v3))) v1) v1)
  by_cases hm6 : c1 v2 v3
  · obtain ⟨p1017, p1018, ea6, eb6⟩ := c1_elim hm6
    have e6_0 : (node p1017 (node p1017 (node (node (node (node p1017 p1017) p1018) (node (node p1017 p1017) p1018)) (node (node p1017 p1017) p1018)))) = v2 := by grind
    subst e6_0
    have e6_1 : (node p1017 (node (node (node (node p1017 p1017) p1018) (node (node p1017 p1017) p1018)) (node (node p1017 p1017) p1018))) = v3 := by grind
    subst e6_1
    rw [op_c1 hm6]
    show v0 = (op (op (op v1 (op (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1)
    have hn7 : ¬ c1 (node v0 v0) (node (node p1017 p1017) p1018) := by
      intro h
      obtain ⟨p1021, p1022, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c2 (node v0 v0) (node (node p1017 p1017) p1018) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c3 (node v0 v0) (node (node p1017 p1017) p1018) := by
      intro h
      obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c4 (node v0 v0) (node (node p1017 p1017) p1018) := by
      intro h
      obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c5 (node v0 v0) (node (node p1017 p1017) p1018) := by
      intro h
      obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn7 hn8 hn9 hn10 hn11]
    show v0 = (op (op (op v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1)
    by_cases hm12 : c1 v1 (node (node v0 v0) (node (node p1017 p1017) p1018))
    · obtain ⟨p1038, p1039, ea12, eb12⟩ := c1_elim hm12
      have e12_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) = v1 := by grind
      subst e12_0
      have e12_1 : (node (node (node v0 v0) (node v0 v0)) p1039) = p1017 := by grind
      subst e12_1
      have e12_2 : (node (node (node v0 v0) (node v0 v0)) p1039) = p1018 := by grind
      subst e12_2
      have e12_3 : (node v0 v0) = p1038 := by grind
      subst e12_3
      rw [op_c1 hm12]
      show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))))
      have hn13 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1042, p1043, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1044, p1045, p1046, p1047, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))))
      have hn18 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1059, p1060, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := by
        intro h
        obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy20 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1039) (node (node (node v0 v0) (node v0 v0)) p1039)) (node (node (node v0 v0) (node v0 v0)) p1039)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1039) (node v0 v0) v0 p1039
      rw [op_c3 hn18 hn19 hy20]
      show v0 = v0
      rfl
    · by_cases hm21 : c2 v1 (node (node v0 v0) (node (node p1017 p1017) p1018))
      · obtain ⟨p1069, p1070, p1071, p1072, ea21, eb21⟩ := c2_elim hm21
        have e21_0 : (node (node p1069 p1069) p1072) = v0 := by grind
        subst e21_0
        have e21_1 : (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) = v1 := by grind
        subst e21_1
        have e21_2 : p1069 = p1017 := by grind
        subst e21_2
        have e21_3 : p1072 = p1018 := by grind
        subst e21_3
        have e21_4 : p1069 = p1070 := by grind
        subst e21_4
        have e21_5 : p1072 = p1071 := by grind
        subst e21_5
        rw [op_c2 hm12 hm21]
        show (node (node p1069 p1069) p1072) = (op (op p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072)))) (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))))
        have hn22 : ¬ c1 p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := by
          intro h
          obtain ⟨p1079, p1080, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := by
          intro h
          obtain ⟨p1081, p1082, p1083, p1084, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c3 p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := by
          intro h
          obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c4 p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := by
          intro h
          obtain ⟨p1089, p1090, p1091, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c5 p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := by
          intro h
          obtain ⟨p1092, p1093, p1094, p1095, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23 hn24 hn25 hn26]
        show (node (node p1069 p1069) p1072) = (op (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072)))) (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))))
        have hy27 : c1 (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072)))) (node p1069 (node (node (node (node p1069 p1069) p1072) (node (node p1069 p1069) p1072)) (node (node p1069 p1069) p1072))) := c1_intro p1069 p1072
        rw [op_c1 hy27]
        show (node (node p1069 p1069) p1072) = (node (node p1069 p1069) p1072)
        rfl
      · by_cases hm28 : c3 v1 (node (node v0 v0) (node (node p1017 p1017) p1018))
        · obtain ⟨p1098, p1099, p1100, p1101, ea28, eb28⟩ := c3_elim hm28
          have e28_0 : (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) = v1 := by grind
          subst e28_0
          have e28_1 : (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)) = p1018 := by grind
          subst e28_1
          have e28_2 : (node v0 v0) = p1099 := by grind
          subst e28_2
          have e28_3 : p1017 = p1100 := by grind
          subst e28_3
          rw [op_c3 hm12 hm21 hm28]
          show v0 = (op (op p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)))))) (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))))
          have hn29 : ¬ c1 p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1112, p1113, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1114, p1115, p1116, p1117, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c3 p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1118, p1119, p1120, p1121, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn32 : ¬ c4 p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn33 : ¬ c5 p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn29 hn30 hn31 hn32 hn33]
          show v0 = (op (node p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)))))) (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))))
          have hn34 : ¬ c1 (node p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)))))) (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1129, p1130, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c2 (node p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)))))) (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := by
            intro h
            obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy36 : c3 (node p1017 (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101)))))) (node p1098 (node (node v0 v0) (node (node p1017 p1017) (node (node p1098 p1098) (node (node (node v0 v0) (node v0 v0)) p1101))))) := c3_intro p1017 p1098 v0 (node (node (node v0 v0) (node v0 v0)) p1101)
          rw [op_c3 hn34 hn35 hy36]
          show v0 = v0
          rfl
        · by_cases hm37 : c4 v1 (node (node v0 v0) (node (node p1017 p1017) p1018))
          · obtain ⟨p1139, p1140, p1141, ea37, eb37⟩ := c4_elim hm37
            have e37_0 : (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) = v1 := by grind
            subst e37_0
            have e37_1 : (node (node v0 v0) (node (node p1017 p1017) p1018)) = p1139 := by grind
            subst e37_1
            rw [op_c4 hm12 hm21 hm28 hm37]
            show v0 = (op (op p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018)))) (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))))
            have hn38 : ¬ c1 p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1155, p1156, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn39 : ¬ c2 p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1157, p1158, p1159, p1160, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn40 : ¬ c3 p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn41 : ¬ c4 p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1165, p1166, p1167, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn42 : ¬ c5 p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1168, p1169, p1170, p1171, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn38 hn39 hn40 hn41 hn42]
            show v0 = (op (node p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018)))) (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))))
            have hn43 : ¬ c1 (node p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018)))) (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := by
              intro h
              obtain ⟨p1172, p1173, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy44 : c2 (node p1140 (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018)))) (node (node (node (node v0 v0) (node (node p1017 p1017) p1018)) (node (node p1140 p1140) p1141)) (node (node v0 v0) (node (node p1017 p1017) p1018))) := c2_intro p1140 v0 (node (node p1017 p1017) p1018) p1141
            rw [op_c2 hn43 hy44]
            show v0 = v0
            rfl
          · have hn45 : ¬ c5 v1 (node (node v0 v0) (node (node p1017 p1017) p1018)) := by
              intro h
              obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c4_intro (node (node v0 v0) (node (node p1017 p1017) p1018)) p1179 (node p1180 p1181)
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm12 hm21 hm28 hm37 hn45]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1)
            have hn46 : ¬ c1 (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1 := by
              intro h
              obtain ⟨p1195, p1196, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn47 : ¬ c2 (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1 := by
              intro h
              obtain ⟨p1197, p1198, p1199, p1200, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn48 : ¬ c3 (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1 := by
              intro h
              obtain ⟨p1201, p1202, p1203, p1204, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn49 : ¬ c4 (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1 := by
              intro h
              obtain ⟨p1205, p1206, p1207, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn50 : ¬ c5 (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1 := by
              intro h
              obtain ⟨p1208, p1209, p1210, p1211, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn46 hn47 hn48 hn49 hn50]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1)
            have hn51 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1 := by
              intro h
              obtain ⟨p1212, p1213, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn52 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1 := by
              intro h
              obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn53 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1 := by
              intro h
              obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy54 : c4 (node (node v1 (node (node v0 v0) (node (node p1017 p1017) p1018))) v1) v1 := c4_intro v1 v0 (node (node p1017 p1017) p1018)
            rw [op_c4 hn51 hn52 hn53 hy54]
            show v0 = v0
            rfl
  · by_cases hm55 : c2 v2 v3
    · obtain ⟨p1225, p1226, p1227, p1228, ea55, eb55⟩ := c2_elim hm55
      have e55_0 : (node p1225 (node (node (node (node p1226 p1226) p1227) (node (node p1225 p1225) p1228)) (node (node p1226 p1226) p1227))) = v2 := by grind
      subst e55_0
      have e55_1 : (node (node (node (node p1226 p1226) p1227) (node (node p1225 p1225) p1228)) (node (node p1226 p1226) p1227)) = v3 := by grind
      subst e55_1
      rw [op_c2 hm6 hm55]
      show v0 = (op (op (op v1 (op (node v0 v0) p1226)) v1) v1)
      have hn56 : ¬ c1 (node v0 v0) p1226 := by
        intro h
        obtain ⟨p1235, p1236, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c2 (node v0 v0) p1226 := by
        intro h
        obtain ⟨p1237, p1238, p1239, p1240, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c3 (node v0 v0) p1226 := by
        intro h
        obtain ⟨p1241, p1242, p1243, p1244, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c4 (node v0 v0) p1226 := by
        intro h
        obtain ⟨p1245, p1246, p1247, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c5 (node v0 v0) p1226 := by
        intro h
        obtain ⟨p1248, p1249, p1250, p1251, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn56 hn57 hn58 hn59 hn60]
      show v0 = (op (op (op v1 (node (node v0 v0) p1226)) v1) v1)
      by_cases hm61 : c1 v1 (node (node v0 v0) p1226)
      · obtain ⟨p1252, p1253, ea61, eb61⟩ := c1_elim hm61
        have e61_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) = v1 := by grind
        subst e61_0
        have e61_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)) = p1226 := by grind
        subst e61_1
        have e61_2 : (node v0 v0) = p1252 := by grind
        subst e61_2
        rw [op_c1 hm61]
        show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))))
        have hn62 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1258, p1259, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn63 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1260, p1261, p1262, p1263, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1268, p1269, p1270, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn62 hn63 hn64 hn65 hn66]
        show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))))
        have hn67 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1275, p1276, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := by
          intro h
          obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy69 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1253) (node (node (node v0 v0) (node v0 v0)) p1253)) (node (node (node v0 v0) (node v0 v0)) p1253)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1253) (node v0 v0) v0 p1253
        rw [op_c3 hn67 hn68 hy69]
        show v0 = v0
        rfl
      · by_cases hm70 : c2 v1 (node (node v0 v0) p1226)
        · obtain ⟨p1285, p1286, p1287, p1288, ea70, eb70⟩ := c2_elim hm70
          have e70_0 : (node (node p1285 p1285) p1288) = v0 := by grind
          subst e70_0
          have e70_1 : (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) = v1 := by grind
          subst e70_1
          have e70_2 : (node (node p1285 p1285) p1288) = p1226 := by grind
          subst e70_2
          have e70_3 : p1285 = p1286 := by grind
          subst e70_3
          have e70_4 : p1288 = p1287 := by grind
          subst e70_4
          rw [op_c2 hm61 hm70]
          show (node (node p1285 p1285) p1288) = (op (op p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288)))) (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))))
          have hn71 : ¬ c1 p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := by
            intro h
            obtain ⟨p1297, p1298, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c2 p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := by
            intro h
            obtain ⟨p1299, p1300, p1301, p1302, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn73 : ¬ c3 p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := by
            intro h
            obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c4 p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := by
            intro h
            obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c5 p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := by
            intro h
            obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn71 hn72 hn73 hn74 hn75]
          show (node (node p1285 p1285) p1288) = (op (node p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288)))) (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))))
          have hy76 : c1 (node p1285 (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288)))) (node p1285 (node (node (node (node p1285 p1285) p1288) (node (node p1285 p1285) p1288)) (node (node p1285 p1285) p1288))) := c1_intro p1285 p1288
          rw [op_c1 hy76]
          show (node (node p1285 p1285) p1288) = (node (node p1285 p1285) p1288)
          rfl
        · by_cases hm77 : c3 v1 (node (node v0 v0) p1226)
          · obtain ⟨p1316, p1317, p1318, p1319, ea77, eb77⟩ := c3_elim hm77
            have e77_0 : (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) = v1 := by grind
            subst e77_0
            have e77_1 : (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))) = p1226 := by grind
            subst e77_1
            have e77_2 : (node v0 v0) = p1317 := by grind
            subst e77_2
            rw [op_c3 hm61 hm70 hm77]
            show v0 = (op (op p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319)))))) (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))))
            have hn78 : ¬ c1 p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1332, p1333, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c2 p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c3 p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c4 p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1342, p1343, p1344, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c5 p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn78 hn79 hn80 hn81 hn82]
            show v0 = (op (node p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319)))))) (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))))
            have hn83 : ¬ c1 (node p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319)))))) (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1349, p1350, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c2 (node p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319)))))) (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := by
              intro h
              obtain ⟨p1351, p1352, p1353, p1354, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy85 : c3 (node p1318 (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319)))))) (node p1316 (node (node v0 v0) (node (node p1318 p1318) (node (node p1316 p1316) (node (node (node v0 v0) (node v0 v0)) p1319))))) := c3_intro p1318 p1316 v0 (node (node (node v0 v0) (node v0 v0)) p1319)
            rw [op_c3 hn83 hn84 hy85]
            show v0 = v0
            rfl
          · by_cases hm86 : c4 v1 (node (node v0 v0) p1226)
            · obtain ⟨p1359, p1360, p1361, ea86, eb86⟩ := c4_elim hm86
              have e86_0 : (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) = v1 := by grind
              subst e86_0
              have e86_1 : (node (node v0 v0) p1226) = p1359 := by grind
              subst e86_1
              rw [op_c4 hm61 hm70 hm77 hm86]
              show v0 = (op (op p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226))) (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)))
              have hn87 : ¬ c1 p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1377, p1378, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn88 : ¬ c2 p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1379, p1380, p1381, p1382, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn89 : ¬ c3 p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1383, p1384, p1385, p1386, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn90 : ¬ c4 p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1387, p1388, p1389, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn91 : ¬ c5 p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1390, p1391, p1392, p1393, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn87 hn88 hn89 hn90 hn91]
              show v0 = (op (node p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226))) (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)))
              have hn92 : ¬ c1 (node p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226))) (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := by
                intro h
                obtain ⟨p1394, p1395, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy93 : c2 (node p1360 (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226))) (node (node (node (node v0 v0) p1226) (node (node p1360 p1360) p1361)) (node (node v0 v0) p1226)) := c2_intro p1360 v0 p1226 p1361
              rw [op_c2 hn92 hy93]
              show v0 = v0
              rfl
            · have hn94 : ¬ c5 v1 (node (node v0 v0) p1226) := by
                intro h
                obtain ⟨p1400, p1401, p1402, p1403, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro (node (node v0 v0) p1226) p1401 (node p1402 p1403)
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm61 hm70 hm77 hm86 hn94]
              show v0 = (op (op (node v1 (node (node v0 v0) p1226)) v1) v1)
              have hn95 : ¬ c1 (node v1 (node (node v0 v0) p1226)) v1 := by
                intro h
                obtain ⟨p1419, p1420, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn96 : ¬ c2 (node v1 (node (node v0 v0) p1226)) v1 := by
                intro h
                obtain ⟨p1421, p1422, p1423, p1424, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn97 : ¬ c3 (node v1 (node (node v0 v0) p1226)) v1 := by
                intro h
                obtain ⟨p1425, p1426, p1427, p1428, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn98 : ¬ c4 (node v1 (node (node v0 v0) p1226)) v1 := by
                intro h
                obtain ⟨p1429, p1430, p1431, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn99 : ¬ c5 (node v1 (node (node v0 v0) p1226)) v1 := by
                intro h
                obtain ⟨p1432, p1433, p1434, p1435, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn95 hn96 hn97 hn98 hn99]
              show v0 = (op (node (node v1 (node (node v0 v0) p1226)) v1) v1)
              have hn100 : ¬ c1 (node (node v1 (node (node v0 v0) p1226)) v1) v1 := by
                intro h
                obtain ⟨p1436, p1437, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn101 : ¬ c2 (node (node v1 (node (node v0 v0) p1226)) v1) v1 := by
                intro h
                obtain ⟨p1438, p1439, p1440, p1441, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn102 : ¬ c3 (node (node v1 (node (node v0 v0) p1226)) v1) v1 := by
                intro h
                obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy103 : c4 (node (node v1 (node (node v0 v0) p1226)) v1) v1 := c4_intro v1 v0 p1226
              rw [op_c4 hn100 hn101 hn102 hy103]
              show v0 = v0
              rfl
    · by_cases hm104 : c3 v2 v3
      · obtain ⟨p1449, p1450, p1451, p1452, ea104, eb104⟩ := c3_elim hm104
        have e104_0 : (node p1449 (node p1450 (node (node p1451 p1451) (node (node p1449 p1449) (node (node p1450 p1450) p1452))))) = v2 := by grind
        subst e104_0
        have e104_1 : (node p1450 (node (node p1451 p1451) (node (node p1449 p1449) (node (node p1450 p1450) p1452)))) = v3 := by grind
        subst e104_1
        rw [op_c3 hm6 hm55 hm104]
        show v0 = (op (op (op v1 (op (node v0 v0) p1451)) v1) v1)
        have hn105 : ¬ c1 (node v0 v0) p1451 := by
          intro h
          obtain ⟨p1463, p1464, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c2 (node v0 v0) p1451 := by
          intro h
          obtain ⟨p1465, p1466, p1467, p1468, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c3 (node v0 v0) p1451 := by
          intro h
          obtain ⟨p1469, p1470, p1471, p1472, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn108 : ¬ c4 (node v0 v0) p1451 := by
          intro h
          obtain ⟨p1473, p1474, p1475, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn109 : ¬ c5 (node v0 v0) p1451 := by
          intro h
          obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn105 hn106 hn107 hn108 hn109]
        show v0 = (op (op (op v1 (node (node v0 v0) p1451)) v1) v1)
        by_cases hm110 : c1 v1 (node (node v0 v0) p1451)
        · obtain ⟨p1480, p1481, ea110, eb110⟩ := c1_elim hm110
          have e110_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) = v1 := by grind
          subst e110_0
          have e110_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)) = p1451 := by grind
          subst e110_1
          have e110_2 : (node v0 v0) = p1480 := by grind
          subst e110_2
          rw [op_c1 hm110]
          show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))))
          have hn111 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1490, p1491, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1500, p1501, p1502, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114 hn115]
          show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))))
          have hn116 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1507, p1508, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := by
            intro h
            obtain ⟨p1509, p1510, p1511, p1512, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy118 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1481) (node (node (node v0 v0) (node v0 v0)) p1481)) (node (node (node v0 v0) (node v0 v0)) p1481)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1481) (node v0 v0) v0 p1481
          rw [op_c3 hn116 hn117 hy118]
          show v0 = v0
          rfl
        · by_cases hm119 : c2 v1 (node (node v0 v0) p1451)
          · obtain ⟨p1517, p1518, p1519, p1520, ea119, eb119⟩ := c2_elim hm119
            have e119_0 : (node (node p1517 p1517) p1520) = v0 := by grind
            subst e119_0
            have e119_1 : (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) = v1 := by grind
            subst e119_1
            have e119_2 : (node (node p1517 p1517) p1520) = p1451 := by grind
            subst e119_2
            have e119_3 : p1517 = p1518 := by grind
            subst e119_3
            have e119_4 : p1520 = p1519 := by grind
            subst e119_4
            rw [op_c2 hm110 hm119]
            show (node (node p1517 p1517) p1520) = (op (op p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520)))) (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))))
            have hn120 : ¬ c1 p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := by
              intro h
              obtain ⟨p1533, p1534, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c2 p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := by
              intro h
              obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c3 p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := by
              intro h
              obtain ⟨p1539, p1540, p1541, p1542, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn123 : ¬ c4 p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := by
              intro h
              obtain ⟨p1543, p1544, p1545, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn124 : ¬ c5 p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := by
              intro h
              obtain ⟨p1546, p1547, p1548, p1549, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn120 hn121 hn122 hn123 hn124]
            show (node (node p1517 p1517) p1520) = (op (node p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520)))) (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))))
            have hy125 : c1 (node p1517 (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520)))) (node p1517 (node (node (node (node p1517 p1517) p1520) (node (node p1517 p1517) p1520)) (node (node p1517 p1517) p1520))) := c1_intro p1517 p1520
            rw [op_c1 hy125]
            show (node (node p1517 p1517) p1520) = (node (node p1517 p1517) p1520)
            rfl
          · by_cases hm126 : c3 v1 (node (node v0 v0) p1451)
            · obtain ⟨p1552, p1553, p1554, p1555, ea126, eb126⟩ := c3_elim hm126
              have e126_0 : (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) = v1 := by grind
              subst e126_0
              have e126_1 : (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))) = p1451 := by grind
              subst e126_1
              have e126_2 : (node v0 v0) = p1553 := by grind
              subst e126_2
              rw [op_c3 hm110 hm119 hm126]
              show v0 = (op (op p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555)))))) (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))))
              have hn127 : ¬ c1 p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1572, p1573, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn128 : ¬ c2 p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1574, p1575, p1576, p1577, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn129 : ¬ c3 p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1578, p1579, p1580, p1581, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn130 : ¬ c4 p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1582, p1583, p1584, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn131 : ¬ c5 p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn127 hn128 hn129 hn130 hn131]
              show v0 = (op (node p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555)))))) (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))))
              have hn132 : ¬ c1 (node p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555)))))) (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1589, p1590, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn133 : ¬ c2 (node p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555)))))) (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := by
                intro h
                obtain ⟨p1591, p1592, p1593, p1594, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy134 : c3 (node p1554 (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555)))))) (node p1552 (node (node v0 v0) (node (node p1554 p1554) (node (node p1552 p1552) (node (node (node v0 v0) (node v0 v0)) p1555))))) := c3_intro p1554 p1552 v0 (node (node (node v0 v0) (node v0 v0)) p1555)
              rw [op_c3 hn132 hn133 hy134]
              show v0 = v0
              rfl
            · by_cases hm135 : c4 v1 (node (node v0 v0) p1451)
              · obtain ⟨p1599, p1600, p1601, ea135, eb135⟩ := c4_elim hm135
                have e135_0 : (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) = v1 := by grind
                subst e135_0
                have e135_1 : (node (node v0 v0) p1451) = p1599 := by grind
                subst e135_1
                rw [op_c4 hm110 hm119 hm126 hm135]
                show v0 = (op (op p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451))) (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)))
                have hn136 : ¬ c1 p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1621, p1622, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn137 : ¬ c2 p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1623, p1624, p1625, p1626, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn138 : ¬ c3 p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1627, p1628, p1629, p1630, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn139 : ¬ c4 p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1631, p1632, p1633, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn140 : ¬ c5 p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1634, p1635, p1636, p1637, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn136 hn137 hn138 hn139 hn140]
                show v0 = (op (node p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451))) (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)))
                have hn141 : ¬ c1 (node p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451))) (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := by
                  intro h
                  obtain ⟨p1638, p1639, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy142 : c2 (node p1600 (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451))) (node (node (node (node v0 v0) p1451) (node (node p1600 p1600) p1601)) (node (node v0 v0) p1451)) := c2_intro p1600 v0 p1451 p1601
                rw [op_c2 hn141 hy142]
                show v0 = v0
                rfl
              · have hn143 : ¬ c5 v1 (node (node v0 v0) p1451) := by
                  intro h
                  obtain ⟨p1644, p1645, p1646, p1647, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c4_intro (node (node v0 v0) p1451) p1645 (node p1646 p1647)
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hm110 hm119 hm126 hm135 hn143]
                show v0 = (op (op (node v1 (node (node v0 v0) p1451)) v1) v1)
                have hn144 : ¬ c1 (node v1 (node (node v0 v0) p1451)) v1 := by
                  intro h
                  obtain ⟨p1667, p1668, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn145 : ¬ c2 (node v1 (node (node v0 v0) p1451)) v1 := by
                  intro h
                  obtain ⟨p1669, p1670, p1671, p1672, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn146 : ¬ c3 (node v1 (node (node v0 v0) p1451)) v1 := by
                  intro h
                  obtain ⟨p1673, p1674, p1675, p1676, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn147 : ¬ c4 (node v1 (node (node v0 v0) p1451)) v1 := by
                  intro h
                  obtain ⟨p1677, p1678, p1679, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn148 : ¬ c5 (node v1 (node (node v0 v0) p1451)) v1 := by
                  intro h
                  obtain ⟨p1680, p1681, p1682, p1683, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn144 hn145 hn146 hn147 hn148]
                show v0 = (op (node (node v1 (node (node v0 v0) p1451)) v1) v1)
                have hn149 : ¬ c1 (node (node v1 (node (node v0 v0) p1451)) v1) v1 := by
                  intro h
                  obtain ⟨p1684, p1685, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn150 : ¬ c2 (node (node v1 (node (node v0 v0) p1451)) v1) v1 := by
                  intro h
                  obtain ⟨p1686, p1687, p1688, p1689, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn151 : ¬ c3 (node (node v1 (node (node v0 v0) p1451)) v1) v1 := by
                  intro h
                  obtain ⟨p1690, p1691, p1692, p1693, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy152 : c4 (node (node v1 (node (node v0 v0) p1451)) v1) v1 := c4_intro v1 v0 p1451
                rw [op_c4 hn149 hn150 hn151 hy152]
                show v0 = v0
                rfl
      · by_cases hm153 : c4 v2 v3
        · obtain ⟨p1697, p1698, p1699, ea153, eb153⟩ := c4_elim hm153
          have e153_0 : (node (node v3 (node (node p1698 p1698) p1699)) v3) = v2 := by grind
          subst e153_0
          have e153_1 : v3 = p1697 := by grind
          subst e153_1
          rw [op_c4 hm6 hm55 hm104 hm153]
          show v0 = (op (op (op v1 (op (node v0 v0) p1698)) v1) v1)
          have hn154 : ¬ c1 (node v0 v0) p1698 := by
            intro h
            obtain ⟨p1713, p1714, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c2 (node v0 v0) p1698 := by
            intro h
            obtain ⟨p1715, p1716, p1717, p1718, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c3 (node v0 v0) p1698 := by
            intro h
            obtain ⟨p1719, p1720, p1721, p1722, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn157 : ¬ c4 (node v0 v0) p1698 := by
            intro h
            obtain ⟨p1723, p1724, p1725, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c5 (node v0 v0) p1698 := by
            intro h
            obtain ⟨p1726, p1727, p1728, p1729, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn154 hn155 hn156 hn157 hn158]
          show v0 = (op (op (op v1 (node (node v0 v0) p1698)) v1) v1)
          by_cases hm159 : c1 v1 (node (node v0 v0) p1698)
          · obtain ⟨p1730, p1731, ea159, eb159⟩ := c1_elim hm159
            have e159_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) = v1 := by grind
            subst e159_0
            have e159_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)) = p1698 := by grind
            subst e159_1
            have e159_2 : (node v0 v0) = p1730 := by grind
            subst e159_2
            rw [op_c1 hm159]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))))
            have hn160 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1744, p1745, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1746, p1747, p1748, p1749, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1750, p1751, p1752, p1753, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1754, p1755, p1756, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1757, p1758, p1759, p1760, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn160 hn161 hn162 hn163 hn164]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))))
            have hn165 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1761, p1762, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := by
              intro h
              obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy167 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1731) (node (node (node v0 v0) (node v0 v0)) p1731)) (node (node (node v0 v0) (node v0 v0)) p1731)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1731) (node v0 v0) v0 p1731
            rw [op_c3 hn165 hn166 hy167]
            show v0 = v0
            rfl
          · by_cases hm168 : c2 v1 (node (node v0 v0) p1698)
            · obtain ⟨p1771, p1772, p1773, p1774, ea168, eb168⟩ := c2_elim hm168
              have e168_0 : (node (node p1771 p1771) p1774) = v0 := by grind
              subst e168_0
              have e168_1 : (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) = v1 := by grind
              subst e168_1
              have e168_2 : (node (node p1771 p1771) p1774) = p1698 := by grind
              subst e168_2
              have e168_3 : p1771 = p1772 := by grind
              subst e168_3
              have e168_4 : p1774 = p1773 := by grind
              subst e168_4
              rw [op_c2 hm159 hm168]
              show (node (node p1771 p1771) p1774) = (op (op p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774)))) (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))))
              have hn169 : ¬ c1 p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := by
                intro h
                obtain ⟨p1791, p1792, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn170 : ¬ c2 p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := by
                intro h
                obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn171 : ¬ c3 p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn172 : ¬ c4 p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := by
                intro h
                obtain ⟨p1801, p1802, p1803, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn173 : ¬ c5 p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := by
                intro h
                obtain ⟨p1804, p1805, p1806, p1807, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn169 hn170 hn171 hn172 hn173]
              show (node (node p1771 p1771) p1774) = (op (node p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774)))) (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))))
              have hy174 : c1 (node p1771 (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774)))) (node p1771 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) p1774)) (node (node p1771 p1771) p1774))) := c1_intro p1771 p1774
              rw [op_c1 hy174]
              show (node (node p1771 p1771) p1774) = (node (node p1771 p1771) p1774)
              rfl
            · by_cases hm175 : c3 v1 (node (node v0 v0) p1698)
              · obtain ⟨p1810, p1811, p1812, p1813, ea175, eb175⟩ := c3_elim hm175
                have e175_0 : (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) = v1 := by grind
                subst e175_0
                have e175_1 : (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))) = p1698 := by grind
                subst e175_1
                have e175_2 : (node v0 v0) = p1811 := by grind
                subst e175_2
                rw [op_c3 hm159 hm168 hm175]
                show v0 = (op (op p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813)))))) (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))))
                have hn176 : ¬ c1 p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1834, p1835, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn177 : ¬ c2 p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1836, p1837, p1838, p1839, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn178 : ¬ c3 p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1840, p1841, p1842, p1843, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn179 : ¬ c4 p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1844, p1845, p1846, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn180 : ¬ c5 p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1847, p1848, p1849, p1850, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn176 hn177 hn178 hn179 hn180]
                show v0 = (op (node p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813)))))) (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))))
                have hn181 : ¬ c1 (node p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813)))))) (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1851, p1852, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn182 : ¬ c2 (node p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813)))))) (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := by
                  intro h
                  obtain ⟨p1853, p1854, p1855, p1856, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy183 : c3 (node p1812 (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813)))))) (node p1810 (node (node v0 v0) (node (node p1812 p1812) (node (node p1810 p1810) (node (node (node v0 v0) (node v0 v0)) p1813))))) := c3_intro p1812 p1810 v0 (node (node (node v0 v0) (node v0 v0)) p1813)
                rw [op_c3 hn181 hn182 hy183]
                show v0 = v0
                rfl
              · by_cases hm184 : c4 v1 (node (node v0 v0) p1698)
                · obtain ⟨p1861, p1862, p1863, ea184, eb184⟩ := c4_elim hm184
                  have e184_0 : (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) = v1 := by grind
                  subst e184_0
                  have e184_1 : (node (node v0 v0) p1698) = p1861 := by grind
                  subst e184_1
                  rw [op_c4 hm159 hm168 hm175 hm184]
                  show v0 = (op (op p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698))) (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)))
                  have hn185 : ¬ c1 p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1887, p1888, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn186 : ¬ c2 p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1889, p1890, p1891, p1892, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn187 : ¬ c3 p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1893, p1894, p1895, p1896, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn188 : ¬ c4 p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1897, p1898, p1899, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn189 : ¬ c5 p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1900, p1901, p1902, p1903, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn185 hn186 hn187 hn188 hn189]
                  show v0 = (op (node p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698))) (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)))
                  have hn190 : ¬ c1 (node p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698))) (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := by
                    intro h
                    obtain ⟨p1904, p1905, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy191 : c2 (node p1862 (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698))) (node (node (node (node v0 v0) p1698) (node (node p1862 p1862) p1863)) (node (node v0 v0) p1698)) := c2_intro p1862 v0 p1698 p1863
                  rw [op_c2 hn190 hy191]
                  show v0 = v0
                  rfl
                · have hn192 : ¬ c5 v1 (node (node v0 v0) p1698) := by
                    intro h
                    obtain ⟨p1910, p1911, p1912, p1913, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro (node (node v0 v0) p1698) p1911 (node p1912 p1913)
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm159 hm168 hm175 hm184 hn192]
                  show v0 = (op (op (node v1 (node (node v0 v0) p1698)) v1) v1)
                  have hn193 : ¬ c1 (node v1 (node (node v0 v0) p1698)) v1 := by
                    intro h
                    obtain ⟨p1937, p1938, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn194 : ¬ c2 (node v1 (node (node v0 v0) p1698)) v1 := by
                    intro h
                    obtain ⟨p1939, p1940, p1941, p1942, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn195 : ¬ c3 (node v1 (node (node v0 v0) p1698)) v1 := by
                    intro h
                    obtain ⟨p1943, p1944, p1945, p1946, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn196 : ¬ c4 (node v1 (node (node v0 v0) p1698)) v1 := by
                    intro h
                    obtain ⟨p1947, p1948, p1949, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn197 : ¬ c5 (node v1 (node (node v0 v0) p1698)) v1 := by
                    intro h
                    obtain ⟨p1950, p1951, p1952, p1953, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn193 hn194 hn195 hn196 hn197]
                  show v0 = (op (node (node v1 (node (node v0 v0) p1698)) v1) v1)
                  have hn198 : ¬ c1 (node (node v1 (node (node v0 v0) p1698)) v1) v1 := by
                    intro h
                    obtain ⟨p1954, p1955, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn199 : ¬ c2 (node (node v1 (node (node v0 v0) p1698)) v1) v1 := by
                    intro h
                    obtain ⟨p1956, p1957, p1958, p1959, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn200 : ¬ c3 (node (node v1 (node (node v0 v0) p1698)) v1) v1 := by
                    intro h
                    obtain ⟨p1960, p1961, p1962, p1963, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy201 : c4 (node (node v1 (node (node v0 v0) p1698)) v1) v1 := c4_intro v1 v0 p1698
                  rw [op_c4 hn198 hn199 hn200 hy201]
                  show v0 = v0
                  rfl
        · have hn202 : ¬ c5 v2 v3 := by
            intro h
            obtain ⟨p1967, p1968, p1969, p1970, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c4_intro v3 p1968 (node p1969 p1970)
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm6 hm55 hm104 hm153 hn202]
          show v0 = (op (op (op v1 (op (node v0 v0) (node v2 v3))) v1) v1)
          have hn203 : ¬ c1 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1984, p1985, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn204 : ¬ c2 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1986, p1987, p1988, p1989, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn205 : ¬ c3 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1990, p1991, p1992, p1993, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn206 : ¬ c4 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1994, p1995, p1996, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn207 : ¬ c5 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1997, p1998, p1999, p2000, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn203 hn204 hn205 hn206 hn207]
          show v0 = (op (op (op v1 (node (node v0 v0) (node v2 v3))) v1) v1)
          by_cases hm208 : c1 v1 (node (node v0 v0) (node v2 v3))
          · obtain ⟨p2001, p2002, ea208, eb208⟩ := c1_elim hm208
            have e208_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) = v1 := by grind
            subst e208_0
            have e208_1 : (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) = v2 := by grind
            subst e208_1
            have e208_2 : (node (node (node v0 v0) (node v0 v0)) p2002) = v3 := by grind
            subst e208_2
            have e208_3 : (node v0 v0) = p2001 := by grind
            subst e208_3
            rw [op_c1 hm208]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))))
            have hn209 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2018, p2019, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn210 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2020, p2021, p2022, p2023, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn211 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2024, p2025, p2026, p2027, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn212 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2028, p2029, p2030, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn213 : ¬ c5 (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2031, p2032, p2033, p2034, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn209 hn210 hn211 hn212 hn213]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))))
            have hn214 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2035, p2036, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn215 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := by
              intro h
              obtain ⟨p2037, p2038, p2039, p2040, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy216 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2002) (node (node (node v0 v0) (node v0 v0)) p2002)) (node (node (node v0 v0) (node v0 v0)) p2002)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2002) (node v0 v0) v0 p2002
            rw [op_c3 hn214 hn215 hy216]
            show v0 = v0
            rfl
          · by_cases hm217 : c2 v1 (node (node v0 v0) (node v2 v3))
            · obtain ⟨p2045, p2046, p2047, p2048, ea217, eb217⟩ := c2_elim hm217
              have e217_0 : (node (node p2045 p2045) p2048) = v0 := by grind
              subst e217_0
              have e217_1 : (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) = v1 := by grind
              subst e217_1
              have e217_2 : (node p2045 p2045) = v2 := by grind
              subst e217_2
              have e217_3 : p2048 = v3 := by grind
              subst e217_3
              have e217_4 : p2045 = p2046 := by grind
              subst e217_4
              have e217_5 : p2048 = p2047 := by grind
              subst e217_5
              rw [op_c2 hm208 hm217]
              show (node (node p2045 p2045) p2048) = (op (op p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048)))) (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))))
              have hn218 : ¬ c1 p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := by
                intro h
                obtain ⟨p2068, p2069, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn219 : ¬ c2 p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := by
                intro h
                obtain ⟨p2070, p2071, p2072, p2073, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn220 : ¬ c3 p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := by
                intro h
                obtain ⟨p2074, p2075, p2076, p2077, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn221 : ¬ c4 p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := by
                intro h
                obtain ⟨p2078, p2079, p2080, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c5 p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := by
                intro h
                obtain ⟨p2081, p2082, p2083, p2084, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn218 hn219 hn220 hn221 hn222]
              show (node (node p2045 p2045) p2048) = (op (node p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048)))) (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))))
              have hy223 : c1 (node p2045 (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048)))) (node p2045 (node (node (node (node p2045 p2045) p2048) (node (node p2045 p2045) p2048)) (node (node p2045 p2045) p2048))) := c1_intro p2045 p2048
              rw [op_c1 hy223]
              show (node (node p2045 p2045) p2048) = (node (node p2045 p2045) p2048)
              rfl
            · by_cases hm224 : c3 v1 (node (node v0 v0) (node v2 v3))
              · obtain ⟨p2087, p2088, p2089, p2090, ea224, eb224⟩ := c3_elim hm224
                have e224_0 : (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) = v1 := by grind
                subst e224_0
                have e224_1 : (node p2089 p2089) = v2 := by grind
                subst e224_1
                have e224_2 : (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)) = v3 := by grind
                subst e224_2
                have e224_3 : (node v0 v0) = p2088 := by grind
                subst e224_3
                rw [op_c3 hm208 hm217 hm224]
                show v0 = (op (op p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)))))) (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))))
                have hn225 : ¬ c1 p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2114, p2115, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn226 : ¬ c2 p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2116, p2117, p2118, p2119, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn227 : ¬ c3 p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn228 : ¬ c4 p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2124, p2125, p2126, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn229 : ¬ c5 p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2127, p2128, p2129, p2130, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn225 hn226 hn227 hn228 hn229]
                show v0 = (op (node p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)))))) (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))))
                have hn230 : ¬ c1 (node p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)))))) (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2131, p2132, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn231 : ¬ c2 (node p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)))))) (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := by
                  intro h
                  obtain ⟨p2133, p2134, p2135, p2136, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy232 : c3 (node p2089 (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090)))))) (node p2087 (node (node v0 v0) (node (node p2089 p2089) (node (node p2087 p2087) (node (node (node v0 v0) (node v0 v0)) p2090))))) := c3_intro p2089 p2087 v0 (node (node (node v0 v0) (node v0 v0)) p2090)
                rw [op_c3 hn230 hn231 hy232]
                show v0 = v0
                rfl
              · by_cases hm233 : c4 v1 (node (node v0 v0) (node v2 v3))
                · obtain ⟨p2141, p2142, p2143, ea233, eb233⟩ := c4_elim hm233
                  have e233_0 : (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) = v1 := by grind
                  subst e233_0
                  have e233_1 : (node (node v0 v0) (node v2 v3)) = p2141 := by grind
                  subst e233_1
                  rw [op_c4 hm208 hm217 hm224 hm233]
                  show v0 = (op (op p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))))
                  have hn234 : ¬ c1 p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2170, p2171, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn235 : ¬ c2 p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2172, p2173, p2174, p2175, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn236 : ¬ c3 p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2176, p2177, p2178, p2179, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn237 : ¬ c4 p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2180, p2181, p2182, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn238 : ¬ c5 p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2183, p2184, p2185, p2186, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn234 hn235 hn236 hn237 hn238]
                  show v0 = (op (node p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))))
                  have hn239 : ¬ c1 (node p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p2187, p2188, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy240 : c2 (node p2142 (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p2142 p2142) p2143)) (node (node v0 v0) (node v2 v3))) := c2_intro p2142 v0 (node v2 v3) p2143
                  rw [op_c2 hn239 hy240]
                  show v0 = v0
                  rfl
                · have hn241 : ¬ c5 v1 (node (node v0 v0) (node v2 v3)) := by
                    intro h
                    obtain ⟨p2193, p2194, p2195, p2196, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c4_intro (node (node v0 v0) (node v2 v3)) p2194 (node p2195 p2196)
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm208 hm217 hm224 hm233 hn241]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v2 v3))) v1) v1)
                  have hn242 : ¬ c1 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p2223, p2224, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn243 : ¬ c2 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p2225, p2226, p2227, p2228, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn244 : ¬ c3 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p2229, p2230, p2231, p2232, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn245 : ¬ c4 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p2233, p2234, p2235, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn246 : ¬ c5 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p2236, p2237, p2238, p2239, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn242 hn243 hn244 hn245 hn246]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1)
                  have hn247 : ¬ c1 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p2240, p2241, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn248 : ¬ c2 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p2242, p2243, p2244, p2245, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn249 : ¬ c3 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p2246, p2247, p2248, p2249, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy250 : c4 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := c4_intro v1 v0 (node v2 v3)
                  rw [op_c4 hn247 hn248 hn249 hy250]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Acb82a032d7

#print axioms MDLab.TermModel.Acb82a032d7.law
