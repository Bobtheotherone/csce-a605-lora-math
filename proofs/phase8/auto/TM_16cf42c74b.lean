/-!
# A term model for  x = ((y*((x*x)*(y*((x*z)*x))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A16cf42c74b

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op (op v0 v2) v0)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op (op v0 v2) v0)))) v1) v1)
  by_cases hm5 : c1 v0 v2
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v0 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v2 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (op (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (op v1 (op (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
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
    show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (op (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (op v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
    have hn10 : ¬ c1 v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm12 : c3 v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))
    · obtain ⟨p1036, p1037, p1038, p1039, ea12, eb12⟩ := c3_elim hm12
      have e12_0 : (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) = v1 := by grind
      subst e12_0
      have e12_1 : (node p1036 p1036) = p1013 := by grind
      subst e12_1
      have e12_2 : (node (node (node p1036 p1036) (node p1036 p1036)) p1014) = p1037 := by grind
      subst e12_2
      have e12_3 : p1036 = p1038 := by grind
      subst e12_3
      have e12_4 : (node (node (node p1036 p1036) (node p1036 p1036)) p1014) = p1039 := by grind
      subst e12_4
      rw [op_c3 hn10 hn11 hm12]
      show (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) = (op (op (op (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (op (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))))
      have hn13 : ¬ c1 (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036 := by
        intro h
        obtain ⟨p1044, p1045, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036 := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036 := by
        intro h
        obtain ⟨p1050, p1051, p1052, p1053, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036 := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16]
      show (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) = (op (op (op (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))))
      have hn17 : ¬ c1 (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036) := by
        intro h
        obtain ⟨p1057, p1058, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c2 (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036) := by
        intro h
        obtain ⟨p1059, p1060, p1061, p1062, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c3 (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036) := by
        intro h
        obtain ⟨p1063, p1064, p1065, p1066, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c4 (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036) := by
        intro h
        obtain ⟨p1067, p1068, p1069, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn17 hn18 hn19 hn20]
      show (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) = (op (op (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))))
      have hn21 : ¬ c1 (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c3 (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c4 (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22 hn23 hn24]
      show (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) = (op (node (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))))
      have hn25 : ¬ c1 (node (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1083, p1084, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 (node (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c3 (node (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := by
        intro h
        obtain ⟨p1089, p1090, p1091, p1092, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy28 : c4 (node (node (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))) p1036)) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))))) (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) := c4_intro (node p1036 (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))))) (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) p1036
      rw [op_c4 hn25 hn26 hn27 hy28]
      show (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)))) = (node (node p1036 p1036) (node (node p1036 p1036) (node (node (node (node (node p1036 p1036) (node p1036 p1036)) p1014) (node (node (node p1036 p1036) (node p1036 p1036)) p1014)) (node (node (node p1036 p1036) (node p1036 p1036)) p1014))))
      rfl
    · by_cases hm29 : c4 v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))
      · obtain ⟨p1096, p1097, p1098, ea29, eb29⟩ := c4_elim hm29
        have e29_0 : (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) = v1 := by grind
        subst e29_0
        have e29_1 : (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) = p1096 := by grind
        subst e29_1
        rw [op_c4 hn10 hn11 hm12 hm29]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (op (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
        have hn30 : ¬ c1 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097 := by
          intro h
          obtain ⟨p1106, p1107, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c2 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097 := by
          intro h
          obtain ⟨p1108, p1109, p1110, p1111, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn32 : ¬ c3 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097 := by
          intro h
          obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c4 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097 := by
          intro h
          obtain ⟨p1116, p1117, p1118, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn30 hn31 hn32 hn33]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
        have hn34 : ¬ c1 (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097) := by
          intro h
          obtain ⟨p1119, p1120, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c2 (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097) := by
          intro h
          obtain ⟨p1121, p1122, p1123, p1124, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c3 (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097) := by
          intro h
          obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c4 (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097) := by
          intro h
          obtain ⟨p1129, p1130, p1131, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn34 hn35 hn36 hn37]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
        have hn38 : ¬ c1 (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1132, p1133, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c2 (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1134, p1135, p1136, p1137, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c3 (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c4 (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1142, p1143, p1144, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn38 hn39 hn40 hn41]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (node (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
        have hn42 : ¬ c1 (node (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1145, p1146, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c2 (node (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1147, p1148, p1149, p1150, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn44 : ¬ c3 (node (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy45 : c4 (node (node (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) p1097)) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := c4_intro (node (node (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1097 p1097) p1098)) (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1097
        rw [op_c4 hn42 hn43 hn44 hy45]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
        rfl
      · rw [op_free hn10 hn11 hm12 hm29]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (op (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn46 : ¬ c1 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1158, p1159, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn47 : ¬ c2 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1160, p1161, p1162, p1163, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c3 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1164, p1165, p1166, p1167, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c4 (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
          intro h
          obtain ⟨p1168, p1169, p1170, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn46 hn47 hn48 hn49]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (op v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn50 : ¬ c1 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
          intro h
          obtain ⟨p1171, p1172, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c2 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
          intro h
          obtain ⟨p1173, p1174, p1175, p1176, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c3 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
          intro h
          obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c4 v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
          intro h
          obtain ⟨p1181, p1182, p1183, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn50 hn51 hn52 hn53]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (op (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn54 : ¬ c1 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1184, p1185, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c2 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1186, p1187, p1188, p1189, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c3 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c4 (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn54 hn55 hn56 hn57]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (op (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn58 : ¬ c1 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1197, p1198, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c2 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c3 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy61 : c4 (node (node v1 (node (node (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := c4_intro v1 (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) (node v1 (node (node (node p1013 p1013) p1014) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))
        rw [op_c4 hn58 hn59 hn60 hy61]
        show (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
        rfl
  · by_cases hm62 : c2 v0 v2
    · obtain ⟨p1210, p1211, p1212, p1213, ea62, eb62⟩ := c2_elim hm62
      have e62_0 : (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = v0 := by grind
      subst e62_0
      have e62_1 : (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)) = v2 := by grind
      subst e62_1
      rw [op_c2 hm5 hm62]
      show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op v1 (op (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (op v1 (op p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
      have hn63 : ¬ c1 p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) := by
        intro h
        obtain ⟨p1220, p1221, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c2 p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) := by
        intro h
        obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn65 : ¬ c3 p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) := by
        intro h
        obtain ⟨p1226, p1227, p1228, p1229, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn66 : ¬ c4 p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) := by
        intro h
        obtain ⟨p1230, p1231, p1232, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn63 hn64 hn65 hn66]
      show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op v1 (op (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (op v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
      have hn67 : ¬ c1 v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) := by
        intro h
        obtain ⟨p1233, p1234, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn68 : ¬ c2 v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) := by
        intro h
        obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm69 : c3 v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))
      · obtain ⟨p1239, p1240, p1241, p1242, ea69, eb69⟩ := c3_elim hm69
        have e69_0 : (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) = v1 := by grind
        subst e69_0
        have e69_1 : (node p1241 p1241) = p1210 := by grind
        subst e69_1
        have e69_2 : (node p1241 p1241) = p1211 := by grind
        subst e69_2
        have e69_3 : p1212 = p1213 := by grind
        subst e69_3
        have e69_4 : (node (node (node p1241 p1241) (node p1241 p1241)) p1212) = p1239 := by grind
        subst e69_4
        have e69_5 : (node p1241 p1241) = p1240 := by grind
        subst e69_5
        have e69_6 : p1212 = p1242 := by grind
        subst e69_6
        rw [op_c3 hn67 hn68 hm69]
        show (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) = (op (op (op (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (op (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))))
        have hn70 : ¬ c1 (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241 := by
          intro h
          obtain ⟨p1249, p1250, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c2 (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241 := by
          intro h
          obtain ⟨p1251, p1252, p1253, p1254, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c3 (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241 := by
          intro h
          obtain ⟨p1255, p1256, p1257, p1258, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c4 (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241 := by
          intro h
          obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn70 hn71 hn72 hn73]
        show (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) = (op (op (op (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))))
        have hn74 : ¬ c1 (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241) := by
          intro h
          obtain ⟨p1262, p1263, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c2 (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241) := by
          intro h
          obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c3 (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241) := by
          intro h
          obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c4 (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241) := by
          intro h
          obtain ⟨p1272, p1273, p1274, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn74 hn75 hn76 hn77]
        show (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) = (op (op (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))))
        have hn78 : ¬ c1 (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1275, p1276, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c2 (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c3 (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c4 (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1285, p1286, p1287, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn78 hn79 hn80 hn81]
        show (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) = (op (node (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))))
        have hn82 : ¬ c1 (node (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1288, p1289, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c2 (node (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c3 (node (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := by
          intro h
          obtain ⟨p1294, p1295, p1296, p1297, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy85 : c4 (node (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))) p1241)) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))))) (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) := c4_intro (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node p1241 p1241) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))))) (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) p1241
        rw [op_c4 hn82 hn83 hn84 hy85]
        show (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212))) = (node (node p1241 p1241) (node (node (node (node (node p1241 p1241) (node p1241 p1241)) p1212) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)) (node (node (node p1241 p1241) (node p1241 p1241)) p1212)))
        rfl
      · by_cases hm86 : c4 v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))
        · obtain ⟨p1301, p1302, p1303, ea86, eb86⟩ := c4_elim hm86
          have e86_0 : (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) = v1 := by grind
          subst e86_0
          have e86_1 : (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) = p1301 := by grind
          subst e86_1
          rw [op_c4 hn67 hn68 hm69 hm86]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (op (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))
          have hn87 : ¬ c1 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302 := by
            intro h
            obtain ⟨p1313, p1314, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302 := by
            intro h
            obtain ⟨p1315, p1316, p1317, p1318, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c3 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302 := by
            intro h
            obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn90 : ¬ c4 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302 := by
            intro h
            obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn87 hn88 hn89 hn90]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))
          have hn91 : ¬ c1 (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302) := by
            intro h
            obtain ⟨p1326, p1327, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c2 (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302) := by
            intro h
            obtain ⟨p1328, p1329, p1330, p1331, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c3 (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302) := by
            intro h
            obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c4 (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302) := by
            intro h
            obtain ⟨p1336, p1337, p1338, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn91 hn92 hn93 hn94]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))
          have hn95 : ¬ c1 (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1339, p1340, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c2 (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1341, p1342, p1343, p1344, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c3 (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c4 (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn95 hn96 hn97 hn98]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (node (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))
          have hn99 : ¬ c1 (node (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1352, p1353, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 (node (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1354, p1355, p1356, p1357, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c3 (node (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1358, p1359, p1360, p1361, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy102 : c4 (node (node (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) p1302)) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := c4_intro (node (node (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node (node p1302 p1302) p1303)) (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) p1302
          rw [op_c4 hn99 hn100 hn101 hy102]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))
          rfl
        · rw [op_free hn67 hn68 hm69 hm86]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op v1 (op (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
          have hn103 : ¬ c1 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1365, p1366, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c2 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1367, p1368, p1369, p1370, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn105 : ¬ c3 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c4 (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))) := by
            intro h
            obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn103 hn104 hn105 hn106]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (op v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
          have hn107 : ¬ c1 v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) := by
            intro h
            obtain ⟨p1378, p1379, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c2 v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) := by
            intro h
            obtain ⟨p1380, p1381, p1382, p1383, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c3 v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) := by
            intro h
            obtain ⟨p1384, p1385, p1386, p1387, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c4 v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))) := by
            intro h
            obtain ⟨p1388, p1389, p1390, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn107 hn108 hn109 hn110]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (op (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
          have hn111 : ¬ c1 (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1 := by
            intro h
            obtain ⟨p1391, p1392, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1 := by
            intro h
            obtain ⟨p1393, p1394, p1395, p1396, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1 := by
            intro h
            obtain ⟨p1397, p1398, p1399, p1400, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1 := by
            intro h
            obtain ⟨p1401, p1402, p1403, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (op (node (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1)
          have hn115 : ¬ c1 (node (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1 := by
            intro h
            obtain ⟨p1404, p1405, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 (node (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1 := by
            intro h
            obtain ⟨p1406, p1407, p1408, p1409, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 (node (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1 := by
            intro h
            obtain ⟨p1410, p1411, p1412, p1413, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy118 : c4 (node (node v1 (node (node (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))))))) v1) v1 := c4_intro v1 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) (node v1 (node p1211 (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))))
          rw [op_c4 hn115 hn116 hn117 hy118]
          show (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212))) = (node p1210 (node (node (node (node p1211 p1211) p1212) (node (node p1210 p1210) p1213)) (node (node p1211 p1211) p1212)))
          rfl
    · by_cases hm119 : c3 v0 v2
      · obtain ⟨p1417, p1418, p1419, p1420, ea119, eb119⟩ := c3_elim hm119
        have e119_0 : (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = v0 := by grind
        subst e119_0
        have e119_1 : (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))) = v2 := by grind
        subst e119_1
        rw [op_c3 hm5 hm62 hm119]
        show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op v1 (op (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (op v1 (op p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
        have hn120 : ¬ c1 p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) := by
          intro h
          obtain ⟨p1431, p1432, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn121 : ¬ c2 p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) := by
          intro h
          obtain ⟨p1433, p1434, p1435, p1436, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn122 : ¬ c3 p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) := by
          intro h
          obtain ⟨p1437, p1438, p1439, p1440, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn123 : ¬ c4 p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) := by
          intro h
          obtain ⟨p1441, p1442, p1443, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn120 hn121 hn122 hn123]
        show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op v1 (op (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (op v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
        have hn124 : ¬ c1 v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) := by
          intro h
          obtain ⟨p1444, p1445, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn125 : ¬ c2 v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) := by
          intro h
          obtain ⟨p1446, p1447, p1448, p1449, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm126 : c3 v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))
        · obtain ⟨p1450, p1451, p1452, p1453, ea126, eb126⟩ := c3_elim hm126
          have e126_0 : (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) = v1 := by grind
          subst e126_0
          have e126_1 : (node p1452 p1452) = p1417 := by grind
          subst e126_1
          have e126_2 : (node p1450 p1450) = p1418 := by grind
          subst e126_2
          have e126_3 : p1419 = p1451 := by grind
          subst e126_3
          have e126_4 : (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)) = p1453 := by grind
          subst e126_4
          rw [op_c3 hn124 hn125 hm126]
          show (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) = (op (op (op (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (op (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))))
          have hn127 : ¬ c1 (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452 := by
            intro h
            obtain ⟨p1464, p1465, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452 := by
            intro h
            obtain ⟨p1466, p1467, p1468, p1469, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452 := by
            intro h
            obtain ⟨p1470, p1471, p1472, p1473, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452 := by
            intro h
            obtain ⟨p1474, p1475, p1476, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130]
          show (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) = (op (op (op (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))))
          have hn131 : ¬ c1 (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452) := by
            intro h
            obtain ⟨p1477, p1478, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452) := by
            intro h
            obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452) := by
            intro h
            obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c4 (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452) := by
            intro h
            obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn131 hn132 hn133 hn134]
          show (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) = (op (op (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))))
          have hn135 : ¬ c1 (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1490, p1491, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c2 (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn137 : ¬ c3 (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn138 : ¬ c4 (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1500, p1501, p1502, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn135 hn136 hn137 hn138]
          show (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) = (op (node (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))))
          have hn139 : ¬ c1 (node (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1503, p1504, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn140 : ¬ c2 (node (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1505, p1506, p1507, p1508, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn141 : ¬ c3 (node (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := by
            intro h
            obtain ⟨p1509, p1510, p1511, p1512, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy142 : c4 (node (node (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))) p1452)) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))))) (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) := c4_intro (node p1450 (node p1419 (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))))) (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) p1452
          rw [op_c4 hn139 hn140 hn141 hy142]
          show (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420))))) = (node (node p1452 p1452) (node (node p1450 p1450) (node (node p1419 p1419) (node (node (node p1452 p1452) (node p1452 p1452)) (node (node (node p1450 p1450) (node p1450 p1450)) p1420)))))
          rfl
        · by_cases hm143 : c4 v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))
          · obtain ⟨p1516, p1517, p1518, ea143, eb143⟩ := c4_elim hm143
            have e143_0 : (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) = v1 := by grind
            subst e143_0
            have e143_1 : (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) = p1516 := by grind
            subst e143_1
            rw [op_c4 hn124 hn125 hm126 hm143]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (op (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))
            have hn144 : ¬ c1 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517 := by
              intro h
              obtain ⟨p1532, p1533, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c2 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517 := by
              intro h
              obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c3 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517 := by
              intro h
              obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c4 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517 := by
              intro h
              obtain ⟨p1542, p1543, p1544, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn144 hn145 hn146 hn147]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))
            have hn148 : ¬ c1 (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517) := by
              intro h
              obtain ⟨p1545, p1546, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn149 : ¬ c2 (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517) := by
              intro h
              obtain ⟨p1547, p1548, p1549, p1550, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c3 (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517) := by
              intro h
              obtain ⟨p1551, p1552, p1553, p1554, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn151 : ¬ c4 (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517) := by
              intro h
              obtain ⟨p1555, p1556, p1557, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn148 hn149 hn150 hn151]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))
            have hn152 : ¬ c1 (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1558, p1559, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c2 (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1560, p1561, p1562, p1563, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c3 (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1564, p1565, p1566, p1567, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c4 (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1568, p1569, p1570, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn152 hn153 hn154 hn155]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (node (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))
            have hn156 : ¬ c1 (node (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1571, p1572, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c2 (node (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1573, p1574, p1575, p1576, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c3 (node (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1577, p1578, p1579, p1580, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy159 : c4 (node (node (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) p1517)) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := c4_intro (node (node (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node (node p1517 p1517) p1518)) (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) p1517
            rw [op_c4 hn156 hn157 hn158 hy159]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))
            rfl
          · rw [op_free hn124 hn125 hm126 hm143]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op v1 (op (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
            have hn160 : ¬ c1 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1584, p1585, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c2 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1586, p1587, p1588, p1589, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c3 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1590, p1591, p1592, p1593, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c4 (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))) := by
              intro h
              obtain ⟨p1594, p1595, p1596, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn160 hn161 hn162 hn163]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (op v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
            have hn164 : ¬ c1 v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) := by
              intro h
              obtain ⟨p1597, p1598, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c2 v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) := by
              intro h
              obtain ⟨p1599, p1600, p1601, p1602, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c3 v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) := by
              intro h
              obtain ⟨p1603, p1604, p1605, p1606, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c4 v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))) := by
              intro h
              obtain ⟨p1607, p1608, p1609, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn164 hn165 hn166 hn167]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (op (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
            have hn168 : ¬ c1 (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1 := by
              intro h
              obtain ⟨p1610, p1611, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1 := by
              intro h
              obtain ⟨p1612, p1613, p1614, p1615, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1 := by
              intro h
              obtain ⟨p1616, p1617, p1618, p1619, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c4 (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1 := by
              intro h
              obtain ⟨p1620, p1621, p1622, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn168 hn169 hn170 hn171]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (op (node (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1)
            have hn172 : ¬ c1 (node (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1 := by
              intro h
              obtain ⟨p1623, p1624, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1 := by
              intro h
              obtain ⟨p1625, p1626, p1627, p1628, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1 := by
              intro h
              obtain ⟨p1629, p1630, p1631, p1632, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy175 : c4 (node (node v1 (node (node (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))))))) v1) v1 := c4_intro v1 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) (node v1 (node p1419 (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))))
            rw [op_c4 hn172 hn173 hn174 hy175]
            show (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420))))) = (node p1417 (node p1418 (node (node p1419 p1419) (node (node p1417 p1417) (node (node p1418 p1418) p1420)))))
            rfl
      · by_cases hm176 : c4 v0 v2
        · obtain ⟨p1636, p1637, p1638, ea176, eb176⟩ := c4_elim hm176
          have e176_0 : (node (node v2 (node (node p1637 p1637) p1638)) v2) = v0 := by grind
          subst e176_0
          have e176_1 : v2 = p1636 := by grind
          subst e176_1
          rw [op_c4 hm5 hm62 hm119 hm176]
          show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op v1 (op (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (op v1 (op p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
          have hn177 : ¬ c1 p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2) := by
            intro h
            obtain ⟨p1652, p1653, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c2 p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2) := by
            intro h
            obtain ⟨p1654, p1655, p1656, p1657, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c3 p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2) := by
            intro h
            obtain ⟨p1658, p1659, p1660, p1661, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c4 p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2) := by
            intro h
            obtain ⟨p1662, p1663, p1664, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn177 hn178 hn179 hn180]
          show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op v1 (op (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (op v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
          by_cases hm181 : c1 v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))
          · obtain ⟨p1665, p1666, ea181, eb181⟩ := c1_elim hm181
            have e181_0 : (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) = v1 := by grind
            subst e181_0
            have e181_1 : (node (node p1637 p1637) p1638) = v2 := by grind
            subst e181_1
            have e181_2 : p1637 = p1665 := by grind
            subst e181_2
            have e181_3 : p1638 = p1666 := by grind
            subst e181_3
            rw [op_c1 hm181]
            show (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) = (op (op (op (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (op (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))))
            have hn182 : ¬ c1 (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638) := by
              intro h
              obtain ⟨p1679, p1680, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c2 (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638) := by
              intro h
              obtain ⟨p1681, p1682, p1683, p1684, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn184 : ¬ c3 (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638) := by
              intro h
              obtain ⟨p1685, p1686, p1687, p1688, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn185 : ¬ c4 (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638) := by
              intro h
              obtain ⟨p1689, p1690, p1691, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn182 hn183 hn184 hn185]
            show (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) = (op (op (op (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))))
            have hn186 : ¬ c1 (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638)) := by
              intro h
              obtain ⟨p1692, p1693, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c2 (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638)) := by
              intro h
              obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn188 : ¬ c3 (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638)) := by
              intro h
              obtain ⟨p1698, p1699, p1700, p1701, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn189 : ¬ c4 (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638)) := by
              intro h
              obtain ⟨p1702, p1703, p1704, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn186 hn187 hn188 hn189]
            show (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) = (op (op (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))))
            have hn190 : ¬ c1 (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1705, p1706, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn191 : ¬ c2 (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn192 : ¬ c3 (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1711, p1712, p1713, p1714, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn193 : ¬ c4 (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1715, p1716, p1717, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn190 hn191 hn192 hn193]
            show (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) = (op (node (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))))
            have hn194 : ¬ c1 (node (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1718, p1719, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn195 : ¬ c2 (node (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1720, p1721, p1722, p1723, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c3 (node (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := by
              intro h
              obtain ⟨p1724, p1725, p1726, p1727, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy197 : c4 (node (node (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))) (node (node p1637 p1637) p1638))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))))) (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) := c4_intro (node p1637 (node p1637 (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)))) (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)
            rw [op_c4 hn194 hn195 hn196 hy197]
            show (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638)) = (node (node (node (node p1637 p1637) p1638) (node (node p1637 p1637) p1638)) (node (node p1637 p1637) p1638))
            rfl
          · have hn198 : ¬ c2 v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) := by
              intro h
              obtain ⟨p1731, p1732, p1733, p1734, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn199 : ¬ c3 v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) := by
              intro h
              obtain ⟨p1735, p1736, p1737, p1738, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro p1735 (node (node p1735 p1735) p1738)
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm200 : c4 v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))
            · obtain ⟨p1751, p1752, p1753, ea200, eb200⟩ := c4_elim hm200
              have e200_0 : (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) = v1 := by grind
              subst e200_0
              have e200_1 : (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) = p1751 := by grind
              subst e200_1
              rw [op_c4 hm181 hn198 hn199 hm200]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (op (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))
              have hn201 : ¬ c1 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752 := by
                intro h
                obtain ⟨p1769, p1770, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c2 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752 := by
                intro h
                obtain ⟨p1771, p1772, p1773, p1774, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn203 : ¬ c3 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752 := by
                intro h
                obtain ⟨p1775, p1776, p1777, p1778, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn204 : ¬ c4 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752 := by
                intro h
                obtain ⟨p1779, p1780, p1781, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn201 hn202 hn203 hn204]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))
              have hn205 : ¬ c1 (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752) := by
                intro h
                obtain ⟨p1782, p1783, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c2 (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752) := by
                intro h
                obtain ⟨p1784, p1785, p1786, p1787, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn207 : ¬ c3 (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752) := by
                intro h
                obtain ⟨p1788, p1789, p1790, p1791, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn208 : ¬ c4 (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752) := by
                intro h
                obtain ⟨p1792, p1793, p1794, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn205 hn206 hn207 hn208]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))
              have hn209 : ¬ c1 (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1795, p1796, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn210 : ¬ c2 (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c3 (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1801, p1802, p1803, p1804, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c4 (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1805, p1806, p1807, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn209 hn210 hn211 hn212]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (node (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))
              have hn213 : ¬ c1 (node (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1808, p1809, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn214 : ¬ c2 (node (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1810, p1811, p1812, p1813, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn215 : ¬ c3 (node (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1814, p1815, p1816, p1817, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy216 : c4 (node (node (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) p1752)) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := c4_intro (node (node (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node (node p1752 p1752) p1753)) (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) (node (node v2 (node (node p1637 p1637) p1638)) v2) p1752
              rw [op_c4 hn213 hn214 hn215 hy216]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (node (node v2 (node (node p1637 p1637) p1638)) v2)
              rfl
            · rw [op_free hm181 hn198 hn199 hm200]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op v1 (op (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
              have hn217 : ¬ c1 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1821, p1822, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn218 : ¬ c2 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1823, p1824, p1825, p1826, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn219 : ¬ c3 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1827, p1828, p1829, p1830, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn220 : ¬ c4 (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))) := by
                intro h
                obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn217 hn218 hn219 hn220]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (op v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
              have hn221 : ¬ c1 v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) := by
                intro h
                obtain ⟨p1834, p1835, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c2 v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) := by
                intro h
                obtain ⟨p1836, p1837, p1838, p1839, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn223 : ¬ c3 v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) := by
                intro h
                obtain ⟨p1840, p1841, p1842, p1843, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn224 : ¬ c4 v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))) := by
                intro h
                obtain ⟨p1844, p1845, p1846, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn221 hn222 hn223 hn224]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (op (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
              have hn225 : ¬ c1 (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1 := by
                intro h
                obtain ⟨p1847, p1848, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn226 : ¬ c2 (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1 := by
                intro h
                obtain ⟨p1849, p1850, p1851, p1852, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn227 : ¬ c3 (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1 := by
                intro h
                obtain ⟨p1853, p1854, p1855, p1856, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn228 : ¬ c4 (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1 := by
                intro h
                obtain ⟨p1857, p1858, p1859, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn225 hn226 hn227 hn228]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (op (node (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1)
              have hn229 : ¬ c1 (node (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1 := by
                intro h
                obtain ⟨p1860, p1861, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn230 : ¬ c2 (node (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1 := by
                intro h
                obtain ⟨p1862, p1863, p1864, p1865, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn231 : ¬ c3 (node (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1 := by
                intro h
                obtain ⟨p1866, p1867, p1868, p1869, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy232 : c4 (node (node v1 (node (node (node (node v2 (node (node p1637 p1637) p1638)) v2) (node (node v2 (node (node p1637 p1637) p1638)) v2)) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2))))) v1) v1 := c4_intro v1 (node (node v2 (node (node p1637 p1637) p1638)) v2) (node v1 (node p1637 (node (node v2 (node (node p1637 p1637) p1638)) v2)))
              rw [op_c4 hn229 hn230 hn231 hy232]
              show (node (node v2 (node (node p1637 p1637) p1638)) v2) = (node (node v2 (node (node p1637 p1637) p1638)) v2)
              rfl
        · rw [op_free hm5 hm62 hm119 hm176]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op (node v0 v2) v0)))) v1) v1)
          have hn233 : ¬ c1 (node v0 v2) v0 := by
            intro h
            obtain ⟨p1873, p1874, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn234 : ¬ c2 (node v0 v2) v0 := by
            intro h
            obtain ⟨p1875, p1876, p1877, p1878, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn235 : ¬ c3 (node v0 v2) v0 := by
            intro h
            obtain ⟨p1879, p1880, p1881, p1882, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn236 : ¬ c4 (node v0 v2) v0 := by
            intro h
            obtain ⟨p1883, p1884, p1885, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn233 hn234 hn235 hn236]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node (node v0 v2) v0)))) v1) v1)
          have hn237 : ¬ c1 v1 (node (node v0 v2) v0) := by
            intro h
            obtain ⟨p1886, p1887, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm238 : c2 v1 (node (node v0 v2) v0)
          · obtain ⟨p1888, p1889, p1890, p1891, ea238, eb238⟩ := c2_elim hm238
            have e238_0 : (node (node p1889 p1889) p1890) = v0 := by grind
            subst e238_0
            have e238_1 : (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) = v1 := by grind
            subst e238_1
            have e238_2 : (node (node p1888 p1888) p1891) = v2 := by grind
            subst e238_2
            rw [op_c2 hn237 hm238]
            show (node (node p1889 p1889) p1890) = (op (op (op (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (op (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))))
            have hn239 : ¬ c1 (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889 := by
              intro h
              obtain ⟨p1909, p1910, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn240 : ¬ c2 (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889 := by
              intro h
              obtain ⟨p1911, p1912, p1913, p1914, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn241 : ¬ c3 (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889 := by
              intro h
              obtain ⟨p1915, p1916, p1917, p1918, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn242 : ¬ c4 (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889 := by
              intro h
              obtain ⟨p1919, p1920, p1921, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn239 hn240 hn241 hn242]
            show (node (node p1889 p1889) p1890) = (op (op (op (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))))
            have hn243 : ¬ c1 (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889) := by
              intro h
              obtain ⟨p1922, p1923, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn244 : ¬ c2 (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889) := by
              intro h
              obtain ⟨p1924, p1925, p1926, p1927, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn245 : ¬ c3 (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889) := by
              intro h
              obtain ⟨p1928, p1929, p1930, p1931, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn246 : ¬ c4 (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889) := by
              intro h
              obtain ⟨p1932, p1933, p1934, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn243 hn244 hn245 hn246]
            show (node (node p1889 p1889) p1890) = (op (op (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))))
            have hn247 : ¬ c1 (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1935, p1936, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn248 : ¬ c2 (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1937, p1938, p1939, p1940, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn249 : ¬ c3 (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1941, p1942, p1943, p1944, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn250 : ¬ c4 (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1945, p1946, p1947, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn247 hn248 hn249 hn250]
            show (node (node p1889 p1889) p1890) = (op (node (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))))
            have hn251 : ¬ c1 (node (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1948, p1949, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn252 : ¬ c2 (node (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1950, p1951, p1952, p1953, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn253 : ¬ c3 (node (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := by
              intro h
              obtain ⟨p1954, p1955, p1956, p1957, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy254 : c4 (node (node (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node (node (node p1889 p1889) p1890) (node (node p1889 p1889) p1890)) p1889)) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890)))) (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) := c4_intro (node p1888 (node (node (node (node p1889 p1889) p1890) (node (node p1888 p1888) p1891)) (node (node p1889 p1889) p1890))) (node (node p1889 p1889) p1890) p1889
            rw [op_c4 hn251 hn252 hn253 hy254]
            show (node (node p1889 p1889) p1890) = (node (node p1889 p1889) p1890)
            rfl
          · have hn255 : ¬ c3 v1 (node (node v0 v2) v0) := by
              intro h
              obtain ⟨p1961, p1962, p1963, p1964, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm256 : c4 v1 (node (node v0 v2) v0)
            · obtain ⟨p1965, p1966, p1967, ea256, eb256⟩ := c4_elim hm256
              have e256_0 : (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) = v1 := by grind
              subst e256_0
              have e256_1 : (node (node v0 v2) v0) = p1965 := by grind
              subst e256_1
              rw [op_c4 hn237 hm238 hn255 hm256]
              show v0 = (op (op (op (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (op (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)))
              have hn257 : ¬ c1 (node v0 v0) p1966 := by
                intro h
                obtain ⟨p1988, p1989, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn258 : ¬ c2 (node v0 v0) p1966 := by
                intro h
                obtain ⟨p1990, p1991, p1992, p1993, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn259 : ¬ c3 (node v0 v0) p1966 := by
                intro h
                obtain ⟨p1994, p1995, p1996, p1997, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c4 (node v0 v0) p1966 := by
                intro h
                obtain ⟨p1998, p1999, p2000, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn257 hn258 hn259 hn260]
              show v0 = (op (op (op (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)))
              have hn261 : ¬ c1 (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966) := by
                intro h
                obtain ⟨p2001, p2002, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn262 : ¬ c2 (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966) := by
                intro h
                obtain ⟨p2003, p2004, p2005, p2006, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn263 : ¬ c3 (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966) := by
                intro h
                obtain ⟨p2007, p2008, p2009, p2010, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm264 : c4 (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)
              · obtain ⟨p2011, p2012, p2013, ea264, eb264⟩ := c4_elim hm264
                have e264_0 : v2 = v0 := by grind
                subst e264_0
                have e264_1 : v2 = p1966 := by grind
                subst e264_1
                have e264_2 : (node (node v2 v2) v2) = p2011 := by grind
                subst e264_2
                have e264_3 : v2 = p2012 := by grind
                subst e264_3
                have e264_4 : p1967 = p2013 := by grind
                subst e264_4
                rw [op_c4 hn261 hn262 hn263 hm264]
                show v2 = (op (op v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2))) (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)))
                have hn265 : ¬ c1 v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := by
                  intro h
                  obtain ⟨p2034, p2035, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn266 : ¬ c2 v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := by
                  intro h
                  obtain ⟨p2036, p2037, p2038, p2039, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn267 : ¬ c3 v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := by
                  intro h
                  obtain ⟨p2040, p2041, p2042, p2043, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn268 : ¬ c4 v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := by
                  intro h
                  obtain ⟨p2044, p2045, p2046, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn265 hn266 hn267 hn268]
                show v2 = (op (node v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2))) (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)))
                have hn269 : ¬ c1 (node v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2))) (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := by
                  intro h
                  obtain ⟨p2047, p2048, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy270 : c2 (node v2 (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2))) (node (node (node (node v2 v2) v2) (node (node v2 v2) p1967)) (node (node v2 v2) v2)) := c2_intro v2 v2 v2 p1967
                rw [op_c2 hn269 hy270]
                show v2 = v2
                rfl
              · rw [op_free hn261 hn262 hn263 hm264]
                show v0 = (op (op (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)))
                have hn271 : ¬ c1 (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2053, p2054, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn272 : ¬ c2 (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2055, p2056, p2057, p2058, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn273 : ¬ c3 (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2059, p2060, p2061, p2062, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn274 : ¬ c4 (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2063, p2064, p2065, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn271 hn272 hn273 hn274]
                show v0 = (op (node (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)))
                have hn275 : ¬ c1 (node (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2066, p2067, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn276 : ¬ c2 (node (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2068, p2069, p2070, p2071, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn277 : ¬ c3 (node (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := by
                  intro h
                  obtain ⟨p2072, p2073, p2074, p2075, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy278 : c4 (node (node (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) (node (node v0 v0) p1966)) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0))) (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) := c4_intro (node (node (node (node v0 v2) v0) (node (node p1966 p1966) p1967)) (node (node v0 v2) v0)) v0 p1966
                rw [op_c4 hn275 hn276 hn277 hy278]
                show v0 = v0
                rfl
            · rw [op_free hn237 hm238 hn255 hm256]
              show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1)
              have hn279 : ¬ c1 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
                intro h
                obtain ⟨p2079, p2080, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c2 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
                intro h
                obtain ⟨p2081, p2082, p2083, p2084, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c3 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
                intro h
                obtain ⟨p2085, p2086, p2087, p2088, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c4 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
                intro h
                obtain ⟨p2089, p2090, p2091, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn279 hn280 hn281 hn282]
              show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1)
              have hn283 : ¬ c1 v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0))) := by
                intro h
                obtain ⟨p2092, p2093, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c2 v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0))) := by
                intro h
                obtain ⟨p2094, p2095, p2096, p2097, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn285 : ¬ c3 v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0))) := by
                intro h
                obtain ⟨p2098, p2099, p2100, p2101, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn286 : ¬ c4 v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0))) := by
                intro h
                obtain ⟨p2102, p2103, p2104, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn283 hn284 hn285 hn286]
              show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1)
              have hn287 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1 := by
                intro h
                obtain ⟨p2105, p2106, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn288 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1 := by
                intro h
                obtain ⟨p2107, p2108, p2109, p2110, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn289 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1 := by
                intro h
                obtain ⟨p2111, p2112, p2113, p2114, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn290 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1 := by
                intro h
                obtain ⟨p2115, p2116, p2117, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn287 hn288 hn289 hn290]
              show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1)
              have hn291 : ¬ c1 (node (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1 := by
                intro h
                obtain ⟨p2118, p2119, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn292 : ¬ c2 (node (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1 := by
                intro h
                obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn293 : ¬ c3 (node (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1 := by
                intro h
                obtain ⟨p2124, p2125, p2126, p2127, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy294 : c4 (node (node v1 (node (node v0 v0) (node v1 (node (node v0 v2) v0)))) v1) v1 := c4_intro v1 v0 (node v1 (node (node v0 v2) v0))
              rw [op_c4 hn291 hn292 hn293 hy294]
              show v0 = v0
              rfl

end MDLab.TermModel.A16cf42c74b

#print axioms MDLab.TermModel.A16cf42c74b.law
